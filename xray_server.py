"""
BlueX (dental_planlama.py) -> HTTP ile son rontgeni yayinlama.
Ayni agdaki her cihaz (Quest XRay Viewer app dahil) http://<pc-ip>:8091/xray/latest.jpg
ile en son secilen rontgeni cekebilir. camlink_stream.py ile ayni desen (standalone,
tek dosyalik, ThreadingHTTPServer).

Kaynak: dental_planlama.py'nin _push_xray_to_vr() yazdigi C:\\BlueX\\xray_push.json
({"xray_path", "patient_name", "timestamp", "done"}). Bu script sadece o dosyayi
izler, dental_planlama.py'ye dokunmaz.

Calistirma: python xray_server.py
"""
import io
import json
import os
import socket
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from PIL import Image

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

PORT = 8091
POLL_INTERVAL = 1.0
XRAY_PUSH_JSON = r"C:\BlueX\xray_push.json"

_lock = threading.Lock()
_latest_jpeg = None
_latest_meta = {"patient_name": "", "timestamp": ""}
_last_xray_path = None
_last_mtime = None


def _load_and_convert(xray_path: str):
    with Image.open(xray_path) as im:
        if im.mode not in ("RGB", "L"):
            im = im.convert("RGB")
        buf = io.BytesIO()
        im.convert("RGB").save(buf, format="JPEG", quality=90)
        return buf.getvalue()


def _poll_loop():
    global _latest_jpeg, _latest_meta, _last_xray_path, _last_mtime
    while True:
        try:
            with open(XRAY_PUSH_JSON, "r", encoding="utf-8") as f:
                payload = json.load(f)
            xray_path = payload.get("xray_path") or ""
            if xray_path:
                try:
                    mtime = os.path.getmtime(xray_path)
                except OSError:
                    mtime = None
                if xray_path != _last_xray_path or mtime != _last_mtime:
                    jpeg = _load_and_convert(xray_path)
                    with _lock:
                        _latest_jpeg = jpeg
                        _latest_meta = {
                            "patient_name": payload.get("patient_name", ""),
                            "timestamp": payload.get("timestamp", ""),
                        }
                        _last_xray_path = xray_path
                        _last_mtime = mtime
                    print(f"[xray_server] yeni rontgen yuklendi: {xray_path}")
            elif _last_xray_path is not None:
                # Bu hastanin rontgeni yok — onceki hastanin gorseli yanlislikla
                # gosterilmeye devam etmesin diye temizle.
                with _lock:
                    _latest_jpeg = None
                    _latest_meta = {"patient_name": payload.get("patient_name", ""), "timestamp": ""}
                    _last_xray_path = None
                    _last_mtime = None
                print("[xray_server] bu hasta icin rontgen yok, temizlendi")
        except FileNotFoundError:
            pass
        except Exception as e:
            print(f"[xray_server] poll hatasi: {e}")
        time.sleep(POLL_INTERVAL)


class XRayHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_GET(self):
        if self.path == "/xray/latest.jpg":
            self._serve_jpeg()
        elif self.path == "/xray/meta.json":
            self._serve_meta()
        else:
            self.send_response(404)
            self.end_headers()

    def _serve_jpeg(self):
        with _lock:
            jpeg = _latest_jpeg
        if jpeg is None:
            self.send_response(503)
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", "image/jpeg")
        self.send_header("Content-Length", str(len(jpeg)))
        self.send_header("Cache-Control", "no-cache, private")
        self.end_headers()
        self.wfile.write(jpeg)

    def _serve_meta(self):
        with _lock:
            meta = dict(_latest_meta)
        body = json.dumps(meta, ensure_ascii=False).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def _local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        return s.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        s.close()


if __name__ == "__main__":
    threading.Thread(target=_poll_loop, daemon=True).start()
    ip = _local_ip()
    print(f"[xray_server] http://{ip}:{PORT}/xray/latest.jpg  (son rontgen, JPEG)")
    print(f"[xray_server] http://{ip}:{PORT}/xray/meta.json  (hasta adi + zaman)")
    print(f"[xray_server] izlenen: {XRAY_PUSH_JSON}")
    ThreadingHTTPServer(("0.0.0.0", PORT), XRayHandler).serve_forever()
