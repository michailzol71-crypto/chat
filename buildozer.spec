[app]
title = LAN-чат
package.name = lanchat
package.domain = org.simplechat
package.version = 1.0.0
source.dir = .
source.include_exts = py
version = 1.0.0

requirements = python3,kivy==2.3.0,cryptography,pyjnius

android.permissions = INTERNET,ACCESS_NETWORK_STATE,ACCESS_WIFI_STATE,CHANGE_WIFI_MULTICAST_STATE

# arm64 — покрывает практически все современные телефоны
android.archs = arm64-v8a
android.api = 34
android.minapi = 24
android.ndk = 26b

fullscreen = 0
orientation = portrait

[buildozer]
log_level = 2
warn_on_root = 1

# Сборку держим в каталоге .buildozer (в .gitignore)
