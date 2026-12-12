# -*- mode: python ; coding: utf-8 -*-

block_cipher = None

a = Analysis(
    ['dental_planlama.py'],
    pathex=[],
    binaries=[],
    datas=[('app.ico', '.'), ('avatar_robot.png', '.'), ('cbct_viewer.html', '.'), ('cbct_libs', 'cbct_libs')],
    hiddenimports=[
        'customtkinter',
        'PIL',
        'PIL.Image',
        'PIL.ImageDraw',
        'PIL.ImageTk',
        'numpy',
        'watchdog',
        'watchdog.observers',
        'watchdog.events',
        'ctypes',
        'ctypes.wintypes',
        'winreg',
        'faster_whisper',
        'ctranslate2',
        'sounddevice',
        'keyboard',
        'edge_tts',
        'aiohttp',
        'certifi',
        'pygame',
        'rawpy',
    ],
    hookspath=[],
    hooksconfig={},
    runtime_hooks=[],
    excludes=[],
    win_no_prefer_redirects=False,
    win_private_assemblies=False,
    cipher=block_cipher,
    noarchive=False,
)

pyz = PYZ(a.pure, a.zipped_data, cipher=block_cipher)

exe = EXE(
    pyz,
    a.scripts,
    a.binaries,
    a.zipfiles,
    a.datas,
    [],
    name='dental_planlama',
    debug=False,
    bootloader_ignore_signals=False,
    strip=False,
    upx=True,
    upx_exclude=[],
    runtime_tmpdir=None,
    console=False,   # no black terminal window
    disable_windowed_traceback=False,
    argv_emulation=False,
    target_arch=None,
    codesign_identity=None,
    entitlements_file=None,
    icon='app.ico',
)
