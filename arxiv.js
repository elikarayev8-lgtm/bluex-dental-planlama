/* Digipex — Həkim kabineti: 🗂 Pasiyent arxivi
   Masaüstü proqramın buluduna (ayrı Supabase layihəsi) yedəklənmiş pasiyentlərin şəkil, rentgen və CBCT-lərinə baxış.
   Yalnız oxuma. Publishable açar ictimaidir; məlumatı RLS qoruyur (hər həkim yalnız öz pasiyentlərini görür). */
(() => {
  const APP_SB = { url: 'https://rletrqsnajhfpfnduwxo.supabase.co', key: 'sb_publishable_1BgT7dDC8eYUQrRizR9vpw_v13OSKxB' };
  const BUCKET = 'patient-images';
  const $a = s => document.querySelector(s);
  const remember = () => localStorage.getItem('dpx_arxiv_remember') !== '0';
  const store = {
    getItem: k => (remember() ? localStorage : sessionStorage).getItem(k),
    setItem: (k, v) => (remember() ? localStorage : sessionStorage).setItem(k, v),
    removeItem: k => { localStorage.removeItem(k); sessionStorage.removeItem(k); }
  };
  let ac = null, patients = [], cur = null, curTab = 'x', started = false, urlCache = new Map(), uid = '';
  // buludda həqiqətən olan fayl: yolu bu istifadəçinin qovluğundadır
  const inCloud = f => !!(f && f.storage_path && (!uid || String(f.storage_path).startsWith(uid + '/')));

  function client() {
    if (!ac && window.supabase) ac = window.supabase.createClient(APP_SB.url, APP_SB.key,
      { auth: { storageKey: 'dpx-app-auth', storage: store, persistSession: true, autoRefreshToken: true, detectSessionInUrl: false } });
    return ac;
  }
  const show = id => ['#axConnect', '#axMain'].forEach(s => $a(s).classList.toggle('hidden', s !== id));
  const ini = n => String(n || '?').trim().split(/\s+/).slice(0, 2).map(w => w[0] || '').join('').toUpperCase();
  const maskTel = t => { const d = String(t || '').replace(/\s+/g, ''); return d.length >= 7 ? d.slice(0, 3) + ' •••• ' + d.slice(-4, -2) + ' ' + d.slice(-2) : (t || ''); };
  const thumbSrc = b => !b ? '' : (b.startsWith('data:') ? b : 'data:image/jpeg;base64,' + b);
  const norm = s => String(s || '').toLocaleLowerCase('az').replace(/ə/g, 'e').replace(/ı/g, 'i').replace(/ö/g, 'o').replace(/ü/g, 'u').replace(/ş/g, 's').replace(/ç/g, 'c').replace(/ğ/g, 'g');
  const p2 = n => String(n).padStart(2, '0');
  const fmtUpd = iso => { if (!iso) return ''; const d = new Date(iso); return `${p2(d.getDate())}.${p2(d.getMonth() + 1)}.${d.getFullYear()}, ${p2(d.getHours())}:${p2(d.getMinutes())}`; };

  // ---- giriş
  async function start() {
    if (started) return; started = true;
    $a('#axRemember').checked = remember();
    const c = client(); if (!c) { showMsg($a('#axMsg'), 'err', 'Bağlantı kitabxanası yüklənmədi.'); return; }
    const { data: { session } } = await c.auth.getSession();
    if (session) { uid = (session.user && session.user.id) || ''; show('#axMain'); loadList(); }
    else {
      show('#axConnect');
      const em = (typeof me !== 'undefined' && me && me.email) || ''; if (em && !$a('#axEmail').value) $a('#axEmail').value = em;
    }
  }
  $a('#axForm').onsubmit = async e => {
    e.preventDefault();
    localStorage.setItem('dpx_arxiv_remember', $a('#axRemember').checked ? '1' : '0');
    const email = $a('#axEmail').value.trim(), password = $a('#axPass').value;
    if (!email || !password) return showMsg($a('#axMsg'), 'err', 'E-mail və şifrəni yazın.');
    $a('#axGo').disabled = true; $a('#axGo').textContent = 'Qoşulur…';
    const { data: si, error } = await client().auth.signInWithPassword({ email, password });
    uid = (si && si.user && si.user.id) || '';
    $a('#axGo').disabled = false; $a('#axGo').textContent = 'Qoş və arxivi aç';
    $a('#axPass').value = '';
    if (error) return showMsg($a('#axMsg'), 'err', /invalid/i.test(error.message) ? 'E-mail və ya şifrə yanlışdır. Proqramda işlətdiyiniz hesabı yazın.' : esc(error.message));
    $a('#axMsg').style.display = 'none'; show('#axMain'); loadList();
  };
  $a('#axLogout').onclick = async () => { await client().auth.signOut(); patients = []; cur = null; urlCache.clear(); show('#axConnect'); };

  // ---- siyahı (yüngül: yalnız ad/yaş/cins/tel; şəkillər pasiyent açılanda gəlir)
  async function loadList() {
    $a('#axList').innerHTML = '<div class="empty">Yüklənir…</div>';
    const { data, error } = await client().from('hastalar')
      .select('hasta_id,updated_at,ad:data->>ad,yas:data->>yas,cinsiyet:data->>cinsiyet,tel:data->>tel,sheher:data->>sheher')
      .order('updated_at', { ascending: false }).limit(2000);
    if (error) {
      if (/JWT|token|auth/i.test(error.message)) { show('#axConnect'); return; }
      $a('#axList').innerHTML = `<div class="empty">Siyahı açılmadı: ${esc(error.message)}</div>`; return;
    }
    patients = (data || []).sort((a, b) => String(a.ad || '').localeCompare(String(b.ad || ''), 'az'));
    const last = (data || []).reduce((m, p) => p.updated_at > m ? p.updated_at : m, '');
    $a('#axCount').textContent = `${patients.length} pasiyent`;
    $a('#axSync').textContent = last ? '☁ son yedək: ' + fmtUpd(last) : '';
    renderList();
    if (!patients.length) $a('#axDetail').innerHTML = '<div class="empty" style="padding:40px 10px">Buludda hələ pasiyent yoxdur. Proqramda pasiyentləri buluda yedəkləyin — burada görünəcək.</div>';
    else if (!cur && window.innerWidth > 800) openPatient(patients[0].hasta_id);
  }
  function renderList() {
    const q = norm($a('#axQ').value.trim());
    const l = patients.filter(p => !q || norm(p.ad).includes(q) || String(p.tel || '').replace(/\D/g, '').includes(q.replace(/\D/g, '') || '§'));
    $a('#axList').innerHTML = l.length ? l.map(p => `<button type="button" class="ax-row${cur && cur.id === p.hasta_id ? ' on' : ''}" data-id="${esc(p.hasta_id)}">
        <span class="ax-av">${esc(ini(p.ad))}</span>
        <span class="ax-rt"><b>${esc(p.ad || 'Adsız')}</b><small>${esc([p.yas ? p.yas + ' yaş' : '', p.cinsiyet].filter(Boolean).join(' · '))}</small></span>
      </button>`).join('') : '<div class="empty">Uyğun pasiyent yoxdur.</div>';
  }
  $a('#axQ').oninput = renderList;
  $a('#axList').onclick = e => { const b = e.target.closest('.ax-row'); if (b) openPatient(b.dataset.id); };

  // ---- pasiyent
  function collect(d) {
    const xr = (Array.isArray(d.rontgenler) ? d.rontgenler : []).filter(x => x && typeof x === 'object')
      .map(x => ({ ...x, kind: 'Rentgen' })).sort((a, b) => dkey(b.tarih) - dkey(a.tarih));
    const cases = [];
    const V = d.vakalar && typeof d.vakalar === 'object' ? d.vakalar : {};
    for (const [id, v] of Object.entries(V)) {
      if (!v || typeof v !== 'object') continue;
      const ph = [];
      for (const [k, lbl] of [['fotolar_ilkin', 'İlkin'], ['fotolar_plan', 'Plan'], ['fotolar_tedavi', 'Müalicə'], ['fotolar', '']])
        (Array.isArray(v[k]) ? v[k] : []).forEach(f => { if (f && typeof f === 'object' && (f.storage_path || f.thumb_b64)) ph.push({ ...f, stage: lbl }); });
      cases.push({ id, title: v.ad || 'Vaka', date: v.tarih || '', photos: ph });
    }
    cases.sort((a, b) => dkey(b.date) - dkey(a.date));
    const cb = (Array.isArray(d.cbct_list) ? d.cbct_list : []).filter(x => x && x.url);
    return { xr, cases, cb, nPh: cases.reduce((s, c) => s + c.photos.length, 0) };
  }
  function dkey(t) { const m = String(t || '').match(/(\d{1,2})\.(\d{1,2})\.(\d{4})/); return m ? +new Date(+m[3], m[2] - 1, +m[1]) : (Date.parse(t) || 0); }

  async function openPatient(id) {
    const p = patients.find(x => x.hasta_id === id); if (!p) return;
    cur = { id, p, d: null }; renderList();
    $a('#axWrap').classList.add('has-sel');
    $a('#axDetail').innerHTML = '<div class="empty" style="padding:40px 10px">Yüklənir…</div>';
    const { data, error } = await client().from('hastalar').select('data').eq('hasta_id', id).maybeSingle();
    if (!cur || cur.id !== id) return;
    if (error || !data) { $a('#axDetail').innerHTML = `<div class="empty">Açılmadı: ${esc((error && error.message) || 'tapılmadı')}</div>`; return; }
    cur.d = data.data || {}; cur.c = collect(cur.d);
    renderDetail();
  }
  function renderDetail() {
    const { p, c } = cur;
    const tabs = [['x', 'Rentgenlər', c.xr.length], ['p', 'Şəkillər', c.nPh], ['k', 'CBCT', c.cb.length]];
    $a('#axDetail').innerHTML = `
      <div class="ax-head">
        <button type="button" class="btn sm ax-back" id="axBack" aria-label="Siyahıya qayıt">←</button>
        <span class="ax-av big">${esc(ini(p.ad))}</span>
        <div style="flex:1 1 160px;min-width:0"><h2>${esc(p.ad || 'Adsız')}</h2>
          <div class="muted">${esc([p.yas ? p.yas + ' yaş' : '', p.cinsiyet, p.sheher].filter(Boolean).join(' · '))}${p.tel ? ' · ☎ ' + esc(maskTel(p.tel)) : ''}</div></div>
        <span class="ax-badge">☁ ${esc(fmtUpd(p.updated_at))}</span>
      </div>
      <div class="ax-tabs">${tabs.map(t => `<button type="button" data-tb="${t[0]}" class="${curTab === t[0] ? 'on' : ''}">${t[1]} <span>${t[2]}</span></button>`).join('')}</div>
      <div id="axBody"></div>`;
    $a('#axBack').onclick = () => { $a('#axWrap').classList.remove('has-sel'); };
    $a('#axDetail .ax-tabs').onclick = e => { const b = e.target.closest('[data-tb]'); if (b) { curTab = b.dataset.tb; renderDetail(); } };
    renderBody();
  }
  function tile(f, i, group) {
    const t = thumbSrc(f.thumb_b64);
    const lbl = [f.stage, f.tarih].filter(Boolean).join(' · ') || (f.dosya || '').split(/[\\/]/).pop();
    return `<button type="button" class="ax-tile" data-g="${group}" data-i="${i}" title="${esc((f.dosya || '').split(/[\\/]/).pop())}">
      <span class="ax-img">${t ? `<img src="${t}" alt="" loading="lazy">` : '<span class="ax-noimg">🦷</span>'}${inCloud(f) ? '' : '<em>yalnız proqramda</em>'}</span>
      <span class="ax-cap">${esc(lbl)}</span></button>`;
  }
  function renderBody() {
    const { c } = cur, el = $a('#axBody');
    if (curTab === 'x') el.innerHTML = c.xr.length ? `<div class="ax-grid">${c.xr.map((f, i) => tile(f, i, 'x')).join('')}</div>` : '<div class="empty">Bu pasiyentin buludda rentgeni yoxdur.</div>';
    else if (curTab === 'p') el.innerHTML = c.cases.filter(v => v.photos.length).length ? c.cases.filter(v => v.photos.length).map(v =>
      `<div class="ax-case"><div class="ax-ch"><b>${esc(v.title)}</b><span class="muted">${esc(v.date)} · ${v.photos.length} şəkil</span></div>
       <div class="ax-grid sm">${v.photos.map((f, i) => tile(f, i, 'p:' + v.id)).join('')}</div></div>`).join('') : '<div class="empty">Bu pasiyentin buludda şəkli yoxdur.</div>';
    else el.innerHTML = c.cb.length ? c.cb.map(k => `<div class="res"><div><b>${esc(k.modality || 'CBCT')}${k.region ? ' · ' + esc(k.region) : ''}</b><div class="muted">${esc([k.center, k.date].filter(Boolean).join(' · '))}</div></div>
        <a class="btn sm primary" href="${esc(k.url)}">🩻 Aç</a></div>`).join('') : '<div class="empty">CBCT yoxdur.</div>';
  }
  $a('#axDetail').addEventListener('click', e => {
    const t = e.target.closest('.ax-tile'); if (!t) return;
    const g = t.dataset.g, list = g === 'x' ? cur.c.xr : (cur.c.cases.find(v => 'p:' + v.id === g) || { photos: [] }).photos;
    openViewer(list, +t.dataset.i, g === 'x');
  });

  // ---- şəkil URL-i (qısa ömürlü imzalı link)
  async function signed(path) {
    const c = urlCache.get(path); if (c && c.exp > Date.now()) return c.url;
    const { data, error } = await client().storage.from(BUCKET).createSignedUrl(path, 600);
    if (error || !data) throw error || new Error('link alınmadı');
    urlCache.set(path, { url: data.signedUrl, exp: Date.now() + 540e3 }); return data.signedUrl;
  }

  // ---- baxış pəncərəsi
  const V = { list: [], i: 0, z: 1, x: 0, y: 0, rot: 0, inv: false, bri: 0, con: 0, xray: false };
  function apply() {
    const img = $a('#axvImg');
    img.style.transform = `translate(${V.x}px, ${V.y}px) scale(${V.z}) rotate(${V.rot}deg)`;
    img.style.filter = `brightness(${1 + V.bri / 100}) contrast(${1 + V.con / 100})${V.inv ? ' invert(1)' : ''}`;
    $a('#axvZoom').textContent = Math.round(V.z * 100) + '%';
    $a('#axvInv').classList.toggle('on', V.inv);
  }
  async function showImg() {
    const f = V.list[V.i]; if (!f) return;
    V.z = 1; V.x = V.y = 0; V.rot = 0; apply();
    const img = $a('#axvImg'); img.removeAttribute('src');
    $a('#axvTitle').textContent = `${cur.p.ad || ''} · ${V.xray ? 'Rentgen' : (f.stage || 'Şəkil')}`;
    $a('#axvSub').textContent = `${f.tarih || ''} · ${V.i + 1} / ${V.list.length}`;
    $a('#axvNote').textContent = '';
    $a('#axvThumbs').innerHTML = V.list.map((g, k) => `<button type="button" data-k="${k}" class="${k === V.i ? 'on' : ''}" aria-label="${k + 1}">${g.thumb_b64 ? `<img src="${thumbSrc(g.thumb_b64)}" alt="">` : '🦷'}</button>`).join('');
    if (f.thumb_b64) img.src = thumbSrc(f.thumb_b64);   // dərhal kiçik versiya
    if (!inCloud(f)) { $a('#axvNote').textContent = 'Tam ölçülü nüsxə buludda yoxdur — kiçik önizləmə göstərilir. Proqramda yenidən yedəkləyin.'; $a('#axvDl').disabled = true; return; }
    $a('#axvDl').disabled = false;
    img.onerror = () => { if (V.list[V.i] === f) $a('#axvNote').textContent = 'Şəkil yüklənmədi. İnterneti yoxlayın və yenidən açın.'; };
    try { const u = await signed(f.storage_path); if (V.list[V.i] === f) img.src = u; }
    catch (e) { $a('#axvNote').textContent = /not found/i.test((e && e.message) || '') ? 'Tam ölçülü nüsxə buludda tapılmadı — kiçik önizləmə göstərilir. Proqramda yenidən yedəkləyin.' : 'Şəkil açılmadı: ' + ((e && e.message) || ''); }
  }
  function openViewer(list, i, xray) {
    Object.assign(V, { list, i, xray, inv: false, bri: 0, con: 0 });
    $a('#axvB').value = 0; $a('#axvC').value = 0;
    $a('#axView').classList.remove('hidden'); document.body.style.overflow = 'hidden';
    showImg();
  }
  function closeViewer() { $a('#axView').classList.add('hidden'); document.body.style.overflow = ''; }
  const step = d => { if (!V.list.length) return; V.i = (V.i + d + V.list.length) % V.list.length; showImg(); };
  $a('#axvClose').onclick = closeViewer;
  $a('#axvPrev').onclick = () => step(-1); $a('#axvNext').onclick = () => step(1);
  $a('#axvIn').onclick = () => { V.z = Math.min(8, V.z * 1.25); apply(); };
  $a('#axvOut').onclick = () => { V.z = Math.max(.2, V.z / 1.25); apply(); };
  $a('#axvRot').onclick = () => { V.rot = (V.rot + 90) % 360; apply(); };
  $a('#axvInv').onclick = () => { V.inv = !V.inv; apply(); };
  $a('#axvB').oninput = e => { V.bri = +e.target.value; apply(); };
  $a('#axvC').oninput = e => { V.con = +e.target.value; apply(); };
  $a('#axvThumbs').onclick = e => { const b = e.target.closest('[data-k]'); if (b) { V.i = +b.dataset.k; showImg(); } };
  $a('#axvDl').onclick = async () => {
    const f = V.list[V.i]; if (!f || !inCloud(f)) return;
    try {
      const { data, error } = await client().storage.from(BUCKET).download(f.storage_path);
      if (error) throw error;
      const name = (f.dosya || f.storage_path).split(/[\\/]/).pop();
      const u = URL.createObjectURL(data), a = document.createElement('a'); a.href = u; a.download = name; document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(u), 30000);
    } catch (e) { toast('<b>Yükləmə alınmadı.</b> ' + esc(e.message || '')); }
  };
  // siçan / barmaq: təkər — zoom, sürüşdür — hərəkət, iki dəfə — sığdır; iki barmaq — zoom
  {
    const st = $a('#axvStage'), pts = new Map(); let drag = null;
    st.addEventListener('wheel', e => { e.preventDefault(); V.z = Math.min(8, Math.max(.2, V.z * (e.deltaY < 0 ? 1.15 : 1 / 1.15))); apply(); }, { passive: false });
    st.addEventListener('pointerdown', e => {
      if (e.target.closest('button')) return;
      st.setPointerCapture(e.pointerId); pts.set(e.pointerId, [e.clientX, e.clientY]);
      if (pts.size === 2) { const [a, b] = [...pts.values()]; drag = { t: 'pinch', d0: Math.hypot(a[0] - b[0], a[1] - b[1]), z0: V.z }; }
      else drag = { t: 'pan', sx: e.clientX, sy: e.clientY, x0: V.x, y0: V.y, moved: false };
    });
    st.addEventListener('pointermove', e => {
      if (!pts.has(e.pointerId)) return; pts.set(e.pointerId, [e.clientX, e.clientY]);
      if (!drag) return;
      if (drag.t === 'pinch' && pts.size >= 2) { const [a, b] = [...pts.values()]; V.z = Math.min(8, Math.max(.2, drag.z0 * Math.hypot(a[0] - b[0], a[1] - b[1]) / Math.max(1, drag.d0))); apply(); }
      else if (drag.t === 'pan') { V.x = drag.x0 + e.clientX - drag.sx; V.y = drag.y0 + e.clientY - drag.sy; if (Math.abs(e.clientX - drag.sx) + Math.abs(e.clientY - drag.sy) > 6) drag.moved = true; apply(); }
    });
    const end = e => {
      pts.delete(e.pointerId);
      if (drag && drag.t === 'pan' && !drag.moved && e.pointerType === 'touch' && V.z === 1) {
        // telefonda: ekranın sol/sağ kənarına toxunma — əvvəlki/növbəti
        const r = st.getBoundingClientRect(); if (e.clientX < r.left + r.width * .2) step(-1); else if (e.clientX > r.right - r.width * .2) step(1);
      }
      if (!pts.size) drag = null;
    };
    st.addEventListener('pointerup', end); st.addEventListener('pointercancel', end);
    st.addEventListener('dblclick', () => { V.z = 1; V.x = V.y = 0; apply(); });
    document.addEventListener('keydown', e => {
      if ($a('#axView').classList.contains('hidden')) return;
      if (e.key === 'Escape') closeViewer(); else if (e.key === 'ArrowLeft') step(-1); else if (e.key === 'ArrowRight') step(1);
    });
  }

  window.arxivOpen = start;
  const sec = document.querySelector('section[data-p="arxiv"]');
  if (sec && !sec.classList.contains('hidden')) start();
})();
