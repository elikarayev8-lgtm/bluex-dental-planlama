"""
Cam Link 4K (RPi HDMI girisi) -> HTTP MJPEG yayini.
Ayni agdaki her cihaz (Quest dahil) http://<pc-ip>:8090/stream ile izleyebilir.
Yakalama ffmpeg subprocess ile yapilir (OpenCV CAP_DSHOW isimle acilamiyor).
Tek dosyalik, standalone: python camlink_stream.py
"""
import os
import shutil
import socket
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

DEVICE_NAME = "Cam Link 4K"
PORT = 8090
TARGET_FPS = 30
JPEG_QUALITY = 5  # ffmpeg mjpeg q:v scale, 2(best)-31(worst)

# UE (bu PC uzerinde Quest Link ile calisiyor) icin dosya tabanli koprus:
# BP_XRayPanel'in kullandigi ImportFileAsTexture2D + Timer deseniyle ayni.
UE_BRIDGE_DIR = r"C:\BlueX"
UE_BRIDGE_FILE = os.path.join(UE_BRIDGE_DIR, "microscope_latest.jpg")
_UE_BRIDGE_TMP = UE_BRIDGE_FILE + ".tmp"

_lock = threading.Lock()
_latest_jpeg = None

SOI = b"\xff\xd8"
EOI = b"\xff\xd9"


def _ffmpeg_path():
    path = shutil.which("ffmpeg")
    if not path:
        raise RuntimeError("ffmpeg bulunamadi (PATH icinde yok)")
    return path


def _spawn_ffmpeg():
    cmd = [
        _ffmpeg_path(), "-hide_banner", "-loglevel", "error",
        "-f", "dshow", "-rtbufsize", "200M",
        "-i", f"video={DEVICE_NAME}",
        "-vf", f"fps={TARGET_FPS}",
        "-f", "mjpeg", "-q:v", str(JPEG_QUALITY),
        "-",
    ]
    return subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)


def _capture_loop():
    global _latest_jpeg
    while True:
        try:
            proc = _spawn_ffmpeg()
        except RuntimeError as e:
            print(f"[camlink_stream] {e}")
            time.sleep(5.0)
            continue

        print(f"[camlink_stream] ffmpeg baslatildi, '{DEVICE_NAME}' yakalaniyor...")
        buf = b""
        got_any_frame = False
        while True:
            chunk = proc.stdout.read(4096)
            if not chunk:
                break
            buf += chunk
            while True:
                start = buf.find(SOI)
                if start == -1:
                    buf = b""
                    break
                end = buf.find(EOI, start + 2)
                if end == -1:
                    if start > 0:
                        buf = buf[start:]
                    break
                frame = buf[start:end + 2]
                buf = buf[end + 2:]
                with _lock:
                    _latest_jpeg = frame
                got_any_frame = True
                try:
                    with open(_UE_BRIDGE_TMP, "wb") as f:
                        f.write(frame)
                    os.replace(_UE_BRIDGE_TMP, UE_BRIDGE_FILE)
                except OSError:
                    pass

        proc.stdout.close()
        err = proc.stderr.read().decode(errors="replace")
        proc.wait()
        if err.strip():
            print(f"[camlink_stream] ffmpeg: {err.strip()[:500]}")
        if not got_any_frame:
            print("[camlink_stream] hic kare gelmedi (cihaz mesgul/sinyal yok?), 3sn sonra tekrar denenecek")
        else:
            print("[camlink_stream] ffmpeg kapandi, yeniden baslatiliyor...")
        time.sleep(3.0)


class StreamHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_GET(self):
        if self.path == "/stream":
            self._serve_mjpeg()
        elif self.path == "/frame.jpg":
            self._serve_single_frame()
        else:
            self.send_response(404)
            self.end_headers()

    def _serve_single_frame(self):
        with _lock:
            jpeg = _latest_jpeg
        if jpeg is None:
            self.send_response(503)
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", "image/jpeg")
        self.send_header("Content-Length", str(len(jpeg)))
        self.end_headers()
        self.wfile.write(jpeg)

    def _serve_mjpeg(self):
        self.send_response(200)
        self.send_header("Age", "0")
        self.send_header("Cache-Control", "no-cache, private")
        self.send_header("Pragma", "no-cache")
        self.send_header("Content-Type", "multipart/x-mixed-replace; boundary=FRAME")
        self.end_headers()
        try:
            last_sent = None
            while True:
                with _lock:
                    jpeg = _latest_jpeg
                if jpeg is None or jpeg is last_sent:
                    time.sleep(0.01)
                    continue
                last_sent = jpeg
                self.wfile.write(b"--FRAME\r\n")
                self.wfile.write(b"Content-Type: image/jpeg\r\n")
                self.wfile.write(f"Content-Length: {len(jpeg)}\r\n\r\n".encode())
                self.wfile.write(jpeg)
                self.wfile.write(b"\r\n")
        except (BrokenPipeError, ConnectionResetError):
            pass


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
    os.makedirs(UE_BRIDGE_DIR, exist_ok=True)
    threading.Thread(target=_capture_loop, daemon=True).start()
    ip = _local_ip()
    print(f"[camlink_stream] http://{ip}:{PORT}/stream  (tarayicida canli izle)")
    print(f"[camlink_stream] http://{ip}:{PORT}/frame.jpg  (tek kare)")
    print(f"[camlink_stream] {UE_BRIDGE_FILE}  (UE icin surekli guncellenen dosya)")
    ThreadingHTTPServer(("0.0.0.0", PORT), StreamHandler).serve_forever()
