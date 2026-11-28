#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LAN-чат без сервера с mesh-маршрутизацией, сквозным шифрованием (E2EE),
проверкой отпечатков ключей (Safety Numbers), защищённым мастер-паролем
хранилищем ключей на диске и зашифрованной передачей файлов.
"""

import base64
import collections
import hashlib
import hmac
import json
import os
import queue
import secrets
import socket
import struct
import sys
import threading
import time

# Android/Kivy-версия: tkinter отсутствует, интерфейс — Kivy (в конце файла).
HAVE_TK = False
ANDROID = "ANDROID_ARGUMENT" in os.environ or os.environ.get("ANDROID_ROOT") is not None

try:
    from cryptography.hazmat.primitives import serialization
    from cryptography.hazmat.primitives.asymmetric.x25519 import (
        X25519PrivateKey,
        X25519PublicKey,
    )
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    HAVE_CRYPTO = True
except ImportError:
    HAVE_CRYPTO = False

TCP_PORT = int(os.environ.get("SIMPLECHAT_TCP_PORT", "51001"))
UDP_PORT = int(os.environ.get("SIMPLECHAT_UDP_PORT", "51000"))
HEADLESS = os.environ.get("SIMPLECHAT_HEADLESS") == "1"

BEACON = b"SCHAT2"
MCAST_GROUP = "239.255.77.77"
ANNOUNCE_INTERVAL = 2.5
CONNECT_INTERVAL = 2.0
MESH_PING_INTERVAL = 8.0
MESH_TIMEOUT = 25.0
DEFAULT_TTL = 6
MAX_MSG_LEN = 2000
MAX_BUF = 512 * 1024              # 512 КБ на строку кадра
MAX_FILE_SIZE = 10 * 1024 * 1024  # 10 МБ лимит на передачу файла
FILE_CHUNK_RAW = 24 * 1024        # 24 КБ сырых данных на чанк
MAX_NICK_LEN = 32
PBKDF2_ITERS = 300_000

instance_id = secrets.token_hex(8)
peers = {}          # (ip, tcp_port) -> сокет прямого соседа
peer_meta = {}      # (ip, tcp_port) -> ("out"/"in", initiator_id)
peer_ids = {}       # (ip, tcp_port) -> instance_id прямого соседа
nicks = {}          # (ip, tcp_port) -> ник прямого соседа
known = {}          # (ip, tcp_port) -> instance_id из UDP-анонсов

seen_msgs = collections.deque(maxlen=2000)
mesh_users = {}     # origin_id -> {"nick": str, "last_seen": float, "hops": int, "pub": bytes|None}

# Хранилище ключей и доверия
trust_db = {}       # nick -> {"pub_b64": str, "verified": bool, "conflict": bool, "new_pub_b64": str|None}
master_password = os.environ.get("SIMPLECHAT_PASSWORD", "")
keystore_encrypted = False

# Состояние приёма файлов: transfer_id -> dict
incoming_files = {}
def _android_files_dir():
    """Каталог приложения на Android (или текущая папка как запасной вариант)."""
    try:
        from jnius import autoclass
        ctx = autoclass("org.kivy.android.PythonActivity").mActivity
        return ctx.getFilesDir().getAbsolutePath()
    except Exception:
        return os.getcwd()


if ANDROID:
    DOWNLOADS_DIR = os.path.join(_android_files_dir(), "SimpleChatDownloads")
else:
    DOWNLOADS_DIR = os.path.join(os.path.expanduser("~"), "SimpleChatDownloads")

lock = threading.Lock()
app = None
raw_nick = os.environ.get("SIMPLECHAT_NICK", "")
nick = raw_nick.strip().replace(" ", "_")[:MAX_NICK_LEN]


def get_keystore_path():
    custom = os.environ.get("SIMPLECHAT_KEYSTORE")
    if custom:
        return custom
    if ANDROID:
        base_dir = _android_files_dir()
    else:
        base_dir = os.path.join(os.path.expanduser("~"), ".simplechat")
    os.makedirs(base_dir, exist_ok=True)
    if TCP_PORT == 51001:
        return os.path.join(base_dir, "keys.json")
    return os.path.join(base_dir, f"keys_{TCP_PORT}.json")


# ---------------- Криптография (X25519 + AEAD) ----------------

_P = (1 << 255) - 19
_A24 = 121665


def _cswap(swap, x2, x3):
    dummy = swap * (x2 ^ x3)
    return x2 ^ dummy, x3 ^ dummy


def _x25519_scalar_mult(k_bytes, u_bytes):
    k = bytearray(k_bytes)
    k[0] &= 248
    k[31] &= 127
    k[31] |= 64
    k_int = int.from_bytes(k, "little")

    u = bytearray(u_bytes)
    u[31] &= 127
    x1 = int.from_bytes(u, "little")
    x2, z2, x3, z3 = 1, 0, x1, 1
    swap = 0

    for t in range(254, -1, -1):
        kt = (k_int >> t) & 1
        swap ^= kt
        x2, x3 = _cswap(swap, x2, x3)
        z2, z3 = _cswap(swap, z2, z3)
        swap = kt

        A = (x2 + z2) % _P
        AA = (A * A) % _P
        B = (x2 - z2) % _P
        BB = (B * B) % _P
        E = (AA - BB) % _P
        C = (x3 + z3) % _P
        D = (x3 - z3) % _P
        DA = (D * A) % _P
        CB = (C * B) % _P
        x3 = pow(DA + CB, 2, _P)
        z3 = (x1 * pow(DA - CB, 2, _P)) % _P
        x2 = (AA * BB) % _P
        z2 = (E * (AA + _A24 * E)) % _P

    x2, x3 = _cswap(swap, x2, x3)
    z2, z3 = _cswap(swap, z2, z3)
    res = (x2 * pow(z2, _P - 2, _P)) % _P
    return res.to_bytes(32, "little")


_BASEPOINT = b"\x09" + b"\x00" * 31


def generate_x25519_keypair():
    if HAVE_CRYPTO:
        priv = X25519PrivateKey.generate()
        priv_bytes = priv.private_bytes(
            serialization.Encoding.Raw,
            serialization.PrivateFormat.Raw,
            serialization.NoEncryption(),
        )
        pub_bytes = priv.public_key().public_bytes(
            serialization.Encoding.Raw,
            serialization.PublicFormat.Raw,
        )
        return priv_bytes, pub_bytes
    priv_bytes = secrets.token_bytes(32)
    pub_bytes = _x25519_scalar_mult(priv_bytes, _BASEPOINT)
    return priv_bytes, pub_bytes


def pub_from_priv(priv_bytes):
    if HAVE_CRYPTO:
        priv = X25519PrivateKey.from_private_bytes(priv_bytes)
        return priv.public_key().public_bytes(
            serialization.Encoding.Raw,
            serialization.PublicFormat.Raw,
        )
    return _x25519_scalar_mult(priv_bytes, _BASEPOINT)


def derive_shared_key(my_priv_bytes, their_pub_bytes, context=b"simplechat-e2ee"):
    if HAVE_CRYPTO:
        priv = X25519PrivateKey.from_private_bytes(my_priv_bytes)
        pub = X25519PublicKey.from_public_bytes(their_pub_bytes)
        shared = priv.exchange(pub)
    else:
        shared = _x25519_scalar_mult(my_priv_bytes, their_pub_bytes)
    return hashlib.sha256(shared + context).digest()


def aead_encrypt(key32, plaintext_bytes, aad=b""):
    nonce = secrets.token_bytes(12)
    if HAVE_CRYPTO:
        ct = AESGCM(key32).encrypt(nonce, plaintext_bytes, aad)
        return nonce + ct
    enc_key = hashlib.sha256(key32 + b"enc").digest()
    mac_key = hashlib.sha256(key32 + b"mac").digest()
    out = bytearray(len(plaintext_bytes))
    counter = 0
    for i in range(0, len(plaintext_bytes), 32):
        ks = hashlib.sha256(enc_key + nonce + counter.to_bytes(4, "big")).digest()
        chunk = plaintext_bytes[i:i + 32]
        for j, b in enumerate(chunk):
            out[i + j] = b ^ ks[j]
        counter += 1
    ct = bytes(out)
    tag = hmac.new(mac_key, aad + nonce + ct, hashlib.sha256).digest()[:16]
    return nonce + ct + tag


def aead_decrypt(key32, blob_bytes, aad=b""):
    if len(blob_bytes) < 28:
        raise ValueError("Слишком короткий шифротекст")
    nonce = blob_bytes[:12]
    if HAVE_CRYPTO:
        return AESGCM(key32).decrypt(nonce, blob_bytes[12:], aad)
    ct = blob_bytes[12:-16]
    tag = blob_bytes[-16:]
    enc_key = hashlib.sha256(key32 + b"enc").digest()
    mac_key = hashlib.sha256(key32 + b"mac").digest()
    expected = hmac.new(mac_key, aad + nonce + ct, hashlib.sha256).digest()[:16]
    if not hmac.compare_digest(tag, expected):
        raise ValueError("Ошибка проверки целостности (MAC)")
    out = bytearray(len(ct))
    counter = 0
    for i in range(0, len(ct), 32):
        ks = hashlib.sha256(enc_key + nonce + counter.to_bytes(4, "big")).digest()
        chunk = ct[i:i + 32]
        for j, b in enumerate(chunk):
            out[i + j] = b ^ ks[j]
        counter += 1
    return bytes(out)


def compute_safety_number(pub_a, pub_b):
    """Симметричный 60-значный отпечаток пары публичных ключей (12 групп по 5 цифр)."""
    ordered = sorted([pub_a, pub_b])
    digest = hashlib.sha512(b"SAFETY_NUM_V1" + ordered[0] + ordered[1]).digest()
    groups = []
    for i in range(12):
        val = int.from_bytes(digest[i * 5:(i + 1) * 5], "big") % 100000
        groups.append(f"{val:05d}")
    return " ".join(groups[:6]) + "\n" + " ".join(groups[6:])


my_priv_key = b""
my_pub_key = b""


# ---------------- Хранилище ключей на диске ----------------

def _derive_storage_key(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, PBKDF2_ITERS, dklen=32)


def save_keystore():
    global keystore_encrypted
    path = get_keystore_path()
    payload = {
        "priv_b64": base64.b64encode(my_priv_key).decode("ascii"),
        "peers": trust_db,
    }
    raw_json = json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")

    if master_password:
        salt = secrets.token_bytes(16)
        k = _derive_storage_key(master_password, salt)
        blob = aead_encrypt(k, raw_json, aad=b"simplechat-keystore-v1")
        wrapper = {
            "encrypted": True,
            "kdf": "pbkdf2-sha256",
            "iters": PBKDF2_ITERS,
            "salt_b64": base64.b64encode(salt).decode("ascii"),
            "blob_b64": base64.b64encode(blob).decode("ascii"),
        }
        out_bytes = json.dumps(wrapper, indent=2).encode("utf-8")
        keystore_encrypted = True
    else:
        wrapper = {
            "encrypted": False,
            "priv_b64": payload["priv_b64"],
            "peers": trust_db,
        }
        out_bytes = json.dumps(wrapper, ensure_ascii=False, indent=2).encode("utf-8")
        keystore_encrypted = False

    tmp_path = path + ".tmp"
    with open(tmp_path, "wb") as f:
        f.write(out_bytes)
    os.replace(tmp_path, path)


def init_keystore(ask_password_cb=None):
    """Загружает или создаёт хранилище ключей на диске."""
    global my_priv_key, my_pub_key, trust_db, master_password, keystore_encrypted
    path = get_keystore_path()
    if not os.path.exists(path):
        my_priv_key, my_pub_key = generate_x25519_keypair()
        if ask_password_cb and not master_password:
            pw = ask_password_cb(
                "Создание хранилища ключей",
                "Задайте мастер-пароль для шифрования файла ключей\n"
                "(оставьте пустым для хранения без пароля):",
            )
            if pw:
                master_password = pw
        save_keystore()
        return

    with open(path, "rb") as f:
        data = json.loads(f.read().decode("utf-8"))

    if data.get("encrypted"):
        keystore_encrypted = True
        salt = base64.b64decode(data["salt_b64"])
        blob = base64.b64decode(data["blob_b64"])
        while True:
            pw = master_password
            if not pw and ask_password_cb:
                pw = ask_password_cb(
                    "Разблокировка ключей",
                    f"Файл ключей зашифрован:\n{path}\n\nВведите мастер-пароль:",
                )
            if pw is None:
                raise ValueError("Разблокировка отменена пользователем")
            try:
                k = _derive_storage_key(pw, salt)
                plain = aead_decrypt(k, blob, aad=b"simplechat-keystore-v1")
                inner = json.loads(plain.decode("utf-8"))
                master_password = pw
                my_priv_key = base64.b64decode(inner["priv_b64"])
                my_pub_key = pub_from_priv(my_priv_key)
                trust_db = inner.get("peers", {})
                return
            except Exception:
                master_password = ""
                if not ask_password_cb:
                    raise ValueError("Неверный мастер-пароль")
    else:
        keystore_encrypted = False
        my_priv_key = base64.b64decode(data["priv_b64"])
        my_pub_key = pub_from_priv(my_priv_key)
        trust_db = data.get("peers", {})


def register_peer_key(peer_nick, pub_bytes):
    """Регистрирует или проверяет публичный ключ собеседника по модели TOFU."""
    if not pub_bytes or len(pub_bytes) != 32 or peer_nick == nick:
        return
    pub_b64 = base64.b64encode(pub_bytes).decode("ascii")
    changed = False
    warn_msg = None
    with lock:
        rec = trust_db.get(peer_nick)
        if rec is None:
            trust_db[peer_nick] = {
                "pub_b64": pub_b64,
                "verified": False,
                "conflict": False,
                "new_pub_b64": None,
            }
            changed = True
        elif rec["pub_b64"] != pub_b64:
            if not rec.get("conflict") or rec.get("new_pub_b64") != pub_b64:
                rec["conflict"] = True
                rec["new_pub_b64"] = pub_b64
                changed = True
                warn_msg = (
                    f"[!] ВНИМАНИЕ: публичный ключ участника {peer_nick} ИЗМЕНИЛСЯ! "
                    f"Возможна попытка подмены (MITM). Отправка ЛС/файлов заблокирована "
                    f"до проверки отпечатка (/verify {peer_nick})."
                )
    if changed:
        save_keystore()
    if warn_msg:
        log(warn_msg, "warn")


def get_trusted_pub_for_send(target_nick):
    """Возвращает 32-байтный публичный ключ получателя или (None, причина_ошибки)."""
    with lock:
        rec = trust_db.get(target_nick)
        if rec is None:
            for info in mesh_users.values():
                if info["nick"] == target_nick and info.get("pub"):
                    pub = info["pub"]
                    break
            else:
                return None, f"Публичный ключ пользователя {target_nick} ещё не получен."
        else:
            if rec.get("conflict"):
                return None, (
                    f"Отправка заблокирована: ключ {target_nick} изменился! "
                    f"Проверьте отпечаток (/verify {target_nick}) и подтвердите (/trust {target_nick})."
                )
            pub = base64.b64decode(rec["pub_b64"])
    return pub, None


# ---------------- Сетевой уровень и маршрутизация ----------------

def log(text, tag="info"):
    if app is not None:
        app.post(text, tag)
    else:
        print(text, flush=True)


def get_local_ipv4_list():
    """Возвращает список всех локальных IPv4-адресов машины (кроме 127.0.0.1)."""
    ips = set()
    try:
        hostname = socket.gethostname()
        for info in socket.getaddrinfo(hostname, None, socket.AF_INET):
            ip = info[4][0]
            if ip and not ip.startswith("127."):
                ips.add(ip)
    except OSError:
        pass
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        if ip and not ip.startswith("127."):
            ips.add(ip)
        s.close()
    except OSError:
        pass
    return sorted(ips)


def get_my_ip():
    ips = get_local_ipv4_list()
    return ips[0] if ips else "127.0.0.1"


def peer_label(key):
    return f"{nicks.get(key, '?')} ({key[0]}:{key[1]})"


def drop(conn):
    with lock:
        for key, c in list(peers.items()):
            if c is conn:
                del peers[key]
                peer_meta.pop(key, None)
                pid = peer_ids.pop(key, None)
                if pid:
                    mesh_users.pop(pid, None)
                break
        else:
            return
    try:
        conn.close()
    except OSError:
        pass
    log(f"[—] {peer_label(key)} отключился")


def register_or_drop(conn, key, role, initiator_id):
    with lock:
        old = peers.get(key)
        if old is None:
            peers[key] = conn
            peer_meta[key] = (role, initiator_id)
            return True
        if old is conn:
            return True
        old_meta = peer_meta.get(key)
        old_init = old_meta[1] if old_meta else ""
        if initiator_id > old_init:
            loser = old
            peers[key] = conn
            peer_meta[key] = (role, initiator_id)
        else:
            loser = conn
    try:
        loser.close()
    except OSError:
        pass
    return loser is not conn


def hello_line():
    pub_b64 = base64.b64encode(my_pub_key).decode("ascii")
    return f"HELLO {instance_id} {TCP_PORT} {nick} {pub_b64}\n".encode("utf-8")


def parse_hello_key(ip, text):
    parts = text.split(maxsplit=4)
    if len(parts) < 4 or parts[0] != "HELLO":
        return None
    try:
        port = int(parts[2])
        if not 1 <= port <= 65535:
            return None
    except ValueError:
        return None
    peer_nick = parts[3].strip().replace(" ", "_")[:MAX_NICK_LEN] or "?"
    pub_bytes = None
    if len(parts) == 5:
        try:
            raw = base64.b64decode(parts[4])
            if len(raw) == 32:
                pub_bytes = raw
        except Exception:
            pass
    return (ip, port), parts[1], peer_nick, pub_bytes


def handle_decrypted_payload(origin_nick, plain_bytes):
    """Разбор расшифрованного E2EE-содержимого: текстовое ЛС или чанк файла."""
    if plain_bytes.startswith(b"TXT:"):
        msg_text = plain_bytes[4:].decode("utf-8", "replace")
        log(f"[ЛС 🔒 от {origin_nick}]: {msg_text}", "pm")
        return

    if plain_bytes.startswith(b"FILE_META:"):
        header = plain_bytes[10:].decode("utf-8", "replace")
        parts = header.split(":", 4)
        if len(parts) != 5:
            return
        tid, size_s, sha_hex, chunks_s, fname = parts
        try:
            fsize = int(size_s)
            total_chunks = int(chunks_s)
        except ValueError:
            return
        if fsize < 0 or fsize > MAX_FILE_SIZE or total_chunks <= 0:
            log(f"[!] Отклонён файл от {origin_nick}: некорректный размер ({fsize} байт)", "warn")
            return
        safe_name = os.path.basename(fname).replace(" ", "") or "file.bin"
        with lock:
            incoming_files[tid] = {
                "from": origin_nick,
                "name": safe_name,
                "size": fsize,
                "sha256": sha_hex,
                "total": total_chunks,
                "chunks": {},
                "started": time.time(),
            }
        log(f"[📁] Входящий зашифрованный файл от {origin_nick}: «{safe_name}» ({fsize} байт)…", "pm")
        return

    if plain_bytes.startswith(b"FILE_CHUNK:"):
        rest = plain_bytes[11:]
        p1 = rest.find(b":")
        if p1 == -1:
            return
        p2 = rest.find(b":", p1 + 1)
        if p2 == -1:
            return
        tid = rest[:p1].decode("ascii", "replace")
        try:
            idx = int(rest[p1 + 1:p2].decode("ascii"))
        except ValueError:
            return
        chunk_data = rest[p2 + 1:]

        completed_info = None
        with lock:
            st = incoming_files.get(tid)
            if not st or st["from"] != origin_nick:
                return
            st["chunks"][idx] = chunk_data
            if len(st["chunks"]) == st["total"]:
                completed_info = incoming_files.pop(tid)

        if completed_info:
            assembled = b"".join(completed_info["chunks"][i] for i in range(completed_info["total"]))
            actual_sha = hashlib.sha256(assembled).hexdigest()
            if len(assembled) != completed_info["size"] or actual_sha != completed_info["sha256"]:
                log(
                    f"[!] Ошибка целостности файла «{completed_info['name']}» от {origin_nick}!",
                    "warn",
                )
                return
            os.makedirs(DOWNLOADS_DIR, exist_ok=True)
            out_path = os.path.join(DOWNLOADS_DIR, completed_info["name"])
            if os.path.exists(out_path):
                stem, ext = os.path.splitext(completed_info["name"])
                out_path = os.path.join(DOWNLOADS_DIR, f"{stem}_{int(time.time())}{ext}")
            with open(out_path, "wb") as f:
                f.write(assembled)
            log(
                f"[✅ 📁] Файл от {origin_nick} сохранён: {out_path} (SHA-256 проверен)",
                "ok",
            )


def route_packet(msg_id, ttl, hops, origin_id, origin_nick, target, payload, exclude_conn=None):
    """Маршрутизация пакета по сети (лавинная рассылка с защитой от петель)."""
    with lock:
        if msg_id in seen_msgs:
            return
        seen_msgs.append(msg_id)
        if origin_id != instance_id:
            prev = mesh_users.get(origin_id, {})
            mesh_users[origin_id] = {
                "nick": origin_nick,
                "last_seen": time.time(),
                "hops": hops,
                "pub": prev.get("pub"),
            }

    if origin_id != instance_id:
        if target == "*":
            log(f"{origin_nick}: {payload}", "msg")
        elif target == "PING":
            if payload:
                try:
                    pub = base64.b64decode(payload)
                    if len(pub) == 32:
                        with lock:
                            if origin_id in mesh_users:
                                mesh_users[origin_id]["pub"] = pub
                        register_peer_key(origin_nick, pub)
                except Exception:
                    pass
        elif target == nick:
            if payload.startswith("ENC:"):
                with lock:
                    rec = trust_db.get(origin_nick)
                    pub_b64 = rec["pub_b64"] if rec else None
                    if not pub_b64:
                        for info in mesh_users.values():
                            if info["nick"] == origin_nick and info.get("pub"):
                                pub_b64 = base64.b64encode(info["pub"]).decode("ascii")
                                break
                if not pub_b64:
                    log(f"[!] Получен зашифрованный пакет от {origin_nick}, но ключ неизвестен.", "warn")
                else:
                    try:
                        sender_pub = base64.b64decode(pub_b64)
                        shared = derive_shared_key(my_priv_key, sender_pub)
                        aad = f"{origin_nick}->{nick}".encode("utf-8")
                        plain = aead_decrypt(shared, base64.b64decode(payload[4:]), aad=aad)
                        handle_decrypted_payload(origin_nick, plain)
                    except Exception as e:
                        log(f"[!] Не удалось расшифровать пакет от {origin_nick}: {e}", "warn")
            else:
                log(f"[ЛС от {origin_nick}]: {payload}", "pm")

    if ttl > 1:
        raw = f"ROUTE {msg_id} {ttl - 1} {hops + 1} {origin_id} {origin_nick} {target} {payload}\n".encode("utf-8")
        with lock:
            conns = [c for c in peers.values() if c is not exclude_conn]
        for conn in conns:
            try:
                conn.sendall(raw)
            except OSError:
                drop(conn)


def recv_loop(conn, ip, key):
    buf = b""
    registered = key is not None
    try:
        while True:
            data = conn.recv(8192)
            if not data:
                break
            buf += data
            if len(buf) > MAX_BUF:
                log("[!] Сосед шлёт слишком длинную строку — отключаюсь", "warn")
                break
            while b"\n" in buf:
                line, buf = buf.split(b"\n", 1)
                text = line.decode("utf-8", "replace").strip()
                if not text:
                    continue
                if not registered:
                    hello = parse_hello_key(ip, text)
                    if hello is None or hello[1] == instance_id:
                        return
                    key, pid, peer_nick, pub_bytes = hello
                    if not register_or_drop(conn, key, "in", pid):
                        return
                    with lock:
                        known[key] = pid
                        peer_ids[key] = pid
                        nicks[key] = peer_nick
                        mesh_users[pid] = {
                            "nick": peer_nick,
                            "last_seen": time.time(),
                            "hops": 1,
                            "pub": pub_bytes,
                        }
                    if pub_bytes:
                        register_peer_key(peer_nick, pub_bytes)
                    registered = True
                    conn.sendall(hello_line())
                    log(f"[+] Сосед подключился: {peer_label(key)}", "ok")
                    send_mesh_ping()
                    continue
                if text.startswith("HELLO "):
                    hello = parse_hello_key(ip, text)
                    if hello and hello[0] == key:
                        _, pid, peer_nick, pub_bytes = hello
                        with lock:
                            known[key] = pid
                            peer_ids[key] = pid
                            nicks[key] = peer_nick
                            mesh_users[pid] = {
                                "nick": peer_nick,
                                "last_seen": time.time(),
                                "hops": 1,
                                "pub": pub_bytes,
                            }
                        if pub_bytes:
                            register_peer_key(peer_nick, pub_bytes)
                        send_mesh_ping()
                    continue
                handle_line(text, key)
    except OSError:
        pass
    finally:
        drop(conn)


def handle_line(text, key):
    if text.startswith("ROUTE "):
        parts = text.split(maxsplit=7)
        if len(parts) < 7:
            return
        _, msg_id, ttl_s, hops_s, orig_id, orig_nick, target = parts[:7]
        payload = parts[7] if len(parts) == 8 else ""
        try:
            ttl = int(ttl_s)
            hops = int(hops_s)
        except ValueError:
            return
        with lock:
            src_conn = peers.get(key)
        route_packet(msg_id, ttl, hops, orig_id, orig_nick, target, payload, exclude_conn=src_conn)
        return

    sender = nicks.get(key, f"{key[0]}:{key[1]}")
    if text.startswith("MSG "):
        log(f"{sender}: {text[4:]}", "msg")


def send_mesh_ping():
    msg_id = secrets.token_hex(6)
    pub_b64 = base64.b64encode(my_pub_key).decode("ascii")
    route_packet(msg_id, DEFAULT_TTL, 1, instance_id, nick, "PING", pub_b64)


def mesh_maintenance_loop():
    while True:
        time.sleep(MESH_PING_INTERVAL)
        send_mesh_ping()
        now = time.time()
        with lock:
            direct_ids = set(peer_ids.values())
            for uid in list(mesh_users.keys()):
                if uid in direct_ids:
                    mesh_users[uid]["last_seen"] = now
                    mesh_users[uid]["hops"] = 1
                elif now - mesh_users[uid]["last_seen"] > MESH_TIMEOUT:
                    del mesh_users[uid]


def server_loop():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        srv.bind(("0.0.0.0", TCP_PORT))
        srv.listen()
    except OSError as e:
        log(f"[!] Не удалось занять TCP-порт {TCP_PORT}: {e}", "warn")
        return
    while True:
        try:
            conn, _ = srv.accept()
        except OSError:
            return
        ip = conn.getpeername()[0]
        threading.Thread(target=recv_loop, args=(conn, ip, None), daemon=True).start()


def _send_discovery_beacons(udp, beacon):
    """Отправляет UDP-анонс через глобальный broadcast, направленные broadcast подсетей и multicast."""
    targets = {("255.255.255.255", UDP_PORT), (MCAST_GROUP, UDP_PORT)}
    local_ips = get_local_ipv4_list()

    for ip in local_ips:
        octets = ip.split(".")
        if len(octets) == 4:
            targets.add((f"{octets[0]}.{octets[1]}.{octets[2]}.255", UDP_PORT))

    for dst in targets:
        try:
            udp.sendto(beacon, dst)
        except OSError:
            pass

    for ip in local_ips:
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                s.bind((ip, 0))
                s.sendto(beacon, ("255.255.255.255", UDP_PORT))
                octets = ip.split(".")
                if len(octets) == 4:
                    s.sendto(beacon, (f"{octets[0]}.{octets[1]}.{octets[2]}.255", UDP_PORT))
                s.sendto(beacon, (MCAST_GROUP, UDP_PORT))
        except OSError:
            pass


def discovery_loop():
    udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    udp.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    udp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    if hasattr(socket, "SO_REUSEPORT"):
        try:
            udp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        except OSError:
            pass
    try:
        udp.bind(("", UDP_PORT))
    except OSError as e:
        log(f"[!] Не удалось занять UDP-порт {UDP_PORT}: {e}", "warn")
        return

    try:
        mreq = struct.pack("4s4s", socket.inet_aton(MCAST_GROUP), socket.inet_aton("0.0.0.0"))
        udp.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
    except OSError:
        pass

    beacon = (BEACON + b"|" + instance_id.encode() + b"|"
              + str(TCP_PORT).encode() + b"|" + nick.encode("utf-8"))
    last = 0.0
    while True:
        udp.settimeout(0.5)
        try:
            data, addr = udp.recvfrom(1024)
            parts = data.split(b"|")
            if (len(parts) == 4 and parts[0] == BEACON
                    and parts[1] != instance_id.encode()):
                try:
                    key = (addr[0], int(parts[2]))
                except ValueError:
                    key = None
                if key:
                    with lock:
                        known[key] = parts[1].decode("ascii", "replace")
                        nicks[key] = parts[3].decode("utf-8", "replace").replace(" ", "_")[:MAX_NICK_LEN]
        except (socket.timeout, OSError):
            pass
        if time.time() - last >= ANNOUNCE_INTERVAL:
            _send_discovery_beacons(udp, beacon)
            last = time.time()


def connect_now(key):
    with lock:
        if key in peers:
            return
    try:
        conn = socket.create_connection(key, timeout=3)
        conn.settimeout(None)
    except OSError:
        return
    if not register_or_drop(conn, key, "out", instance_id):
        return
    try:
        conn.sendall(hello_line())
    except OSError:
        drop(conn)
        return
    log(f"[+] Подключился к соседу: {peer_label(key)}", "ok")
    threading.Thread(target=recv_loop, args=(conn, key[0], key), daemon=True).start()


def connector_loop():
    while True:
        with lock:
            targets = [key for key, pid in known.items()
                       if key not in peers and pid > instance_id]
        for key in targets:
            connect_now(key)
        time.sleep(CONNECT_INTERVAL)


def broadcast_message(text):
    msg_id = secrets.token_hex(6)
    route_packet(msg_id, DEFAULT_TTL, 1, instance_id, nick, "*", text)


def _send_encrypted_blob(to_nick, plain_bytes):
    """Шифрует произвольные байты для to_nick и отправляет через mesh-маршрутизатор."""
    their_pub, err = get_trusted_pub_for_send(to_nick)
    if err:
        return False, err
    shared = derive_shared_key(my_priv_key, their_pub)
    aad = f"{nick}->{to_nick}".encode("utf-8")
    ct = aead_encrypt(shared, plain_bytes, aad=aad)
    payload = "ENC:" + base64.b64encode(ct).decode("ascii")
    msg_id = secrets.token_hex(6)
    route_packet(msg_id, DEFAULT_TTL, 1, instance_id, nick, to_nick, payload)
    return True, None


def send_private(to_nick, text):
    ok, err = _send_encrypted_blob(to_nick, b"TXT:" + text.encode("utf-8"))
    if not ok:
        return f"[!] {err}", "warn"
    return f"[ЛС 🔒 → {to_nick}] {nick}: {text}", "pm"


def send_file_encrypted(to_nick, filepath):
    """Читает файл, шифрует каждый чанк E2EE и отправляет получателю."""
    if not os.path.isfile(filepath):
        log(f"[!] Файл не найден: {filepath}", "warn")
        return
    fsize = os.path.getsize(filepath)
    if fsize > MAX_FILE_SIZE:
        log(f"[!] Файл слишком большой ({fsize} байт). Максимум: {MAX_FILE_SIZE} байт.", "warn")
        return

    _, err = get_trusted_pub_for_send(to_nick)
    if err:
        log(f"[!] {err}", "warn")
        return

    with open(filepath, "rb") as f:
        data = f.read()

    sha_hex = hashlib.sha256(data).hexdigest()
    fname = os.path.basename(filepath).replace(":", "_")
    tid = secrets.token_hex(6)
    chunks = [data[i:i + FILE_CHUNK_RAW] for i in range(0, len(data), FILE_CHUNK_RAW)] or [b""]

    meta = f"FILE_META:{tid}:{len(data)}:{sha_hex}:{len(chunks)}:{fname}".encode("utf-8")
    ok, err = _send_encrypted_blob(to_nick, meta)
    if not ok:
        log(f"[!] {err}", "warn")
        return

    log(f"[📁] Отправка зашифрованного файла «{fname}» ({len(data)} байт) → {to_nick}…", "pm")
    for idx, ch in enumerate(chunks):
        header = f"FILE_CHUNK:{tid}:{idx}:".encode("ascii")
        ok, err = _send_encrypted_blob(to_nick, header + ch)
        if not ok:
            log(f"[!] Ошибка при передаче чанка {idx}: {err}", "warn")
            return
        time.sleep(0.015)

    log(f"[✅ 📁] Файл «{fname}» успешно отправлен пользователю {to_nick}.", "ok")


def parse_addr(arg):
    if ":" in arg:
        host, _, port = arg.rpartition(":")
        try:
            return (host, int(port))
        except (ValueError, TypeError):
            return None
    return (arg, TCP_PORT)


def format_verify_info(target_nick):
    with lock:
        rec = trust_db.get(target_nick)
    if not rec:
        return None, f"Ключ для пользователя «{target_nick}» не найден."
    cur_b64 = rec.get("new_pub_b64") if rec.get("conflict") else rec["pub_b64"]
    their_pub = base64.b64decode(cur_b64)
    sn = compute_safety_number(my_pub_key, their_pub)
    status = "⚠️ КОНФЛИКТ КЛЮЧА (изменился!)" if rec.get("conflict") else (
        "✅ Подтверждён" if rec.get("verified") else "🔒 Запомнен (TOFU, не проверен)"
    )
    info = (
        f"Участник: {target_nick}\n"
        f"Статус: {status}\n\n"
        f"Safety Number (сверьте лично или по голосовой связи):\n{sn}"
    )
    return info, None


def trust_peer_key(target_nick):
    with lock:
        rec = trust_db.get(target_nick)
        if not rec:
            return False, f"Ключ для «{target_nick}» не найден."
        if rec.get("conflict") and rec.get("new_pub_b64"):
            rec["pub_b64"] = rec["new_pub_b64"]
            rec["new_pub_b64"] = None
            rec["conflict"] = False
        rec["verified"] = True
    save_keystore()
    return True, f"[✅] Ключ участника {target_nick} подтверждён и сохранён на диск."


def forget_peer_key(target_nick):
    with lock:
        if target_nick not in trust_db:
            return False, f"Ключ для «{target_nick}» не найден."
        del trust_db[target_nick]
    save_keystore()
    return True, f"[i] Ключ участника {target_nick} удалён из хранилища."


def on_command(msg):
    if msg == "/help":
        log(HELP)
    elif msg.startswith("/connect"):
        parts = msg.split(maxsplit=1)
        if len(parts) < 2:
            log("[i] Использование: /connect <ip>[:порт]", "warn")
            return
        key = parse_addr(parts[1].strip())
        if key is None:
            log("[i] Некорректный адрес", "warn")
            return
        threading.Thread(target=connect_now, args=(key,), daemon=True).start()
    elif msg.startswith("/pm "):
        parts = msg.split(maxsplit=2)
        if len(parts) < 3 or not parts[2].strip():
            log("[i] Использование: /pm <ник> <сообщение>", "warn")
            return
        out, tag = send_private(parts[1].strip(), parts[2].strip())
        log(out, tag)
    elif msg.startswith("/sendfile "):
        parts = msg.split(maxsplit=2)
        if len(parts) < 3 or not parts[2].strip():
            log("[i] Использование: /sendfile <ник> <путь_к_файлу>", "warn")
            return
        target_nick = parts[1].strip()
        fpath = parts[2].strip().strip('"')
        threading.Thread(target=send_file_encrypted, args=(target_nick, fpath), daemon=True).start()
    elif msg.startswith("/verify "):
        target_nick = msg.split(maxsplit=1)[1].strip()
        info, err = format_verify_info(target_nick)
        log(info if info else f"[!] {err}", "info" if info else "warn")
    elif msg.startswith("/trust "):
        target_nick = msg.split(maxsplit=1)[1].strip()
        ok, out = trust_peer_key(target_nick)
        log(out, "ok" if ok else "warn")
    elif msg.startswith("/forget "):
        target_nick = msg.split(maxsplit=1)[1].strip()
        ok, out = forget_peer_key(target_nick)
        log(out, "info" if ok else "warn")
    elif msg == "/keys":
        with lock:
            items = list(trust_db.items())
        enc_state = "🔐 PBKDF2-SHA256" if keystore_encrypted else "🔓 Открытый JSON"
        log(f"Хранилище: {get_keystore_path()} [{enc_state}]", "info")
        if not items:
            log("  (сохранённых ключей собеседников пока нет)", "info")
        for u, r in items:
            st = "⚠️ КОНФЛИКТ" if r.get("conflict") else ("✅ Проверен" if r.get("verified") else "🔒 TOFU")
            log(f"  • {u}: {st} ({r['pub_b64'][:16]}…)", "info")
    else:
        broadcast_message(msg)
        log(f"{nick}: {msg}", "self")


HELP = """Команды (дублируются в меню):
/help                        — эта справка
/connect <ip>[:порт]         — подключиться вручную (мост между подсетями)
/pm <ник> <текст>            — зашифрованное E2EE личное сообщение
/sendfile <ник> <путь>       — отправить файл (до 10 МБ) со сквозным шифрованием
/verify <ник>                — показать 60-значный Safety Number участника
/trust <ник>                 — подтвердить ключ участника
/forget <ник>                — удалить сохранённый ключ участника с диска
/keys                        — список сохранённых ключей и статус шифрования"""



# ---------------- Режим без GUI ----------------

def headless_cli():
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        if line == "/help":
            log(HELP)
        elif line == "/quit":
            os._exit(0)
        elif line.startswith("discover "):
            parts = line.split()
            if len(parts) == 4:
                try:
                    key = (parts[1], int(parts[2]))
                except ValueError:
                    continue
                with lock:
                    known[key] = parts[3]
                    nicks[key] = parts[3].replace(" ", "_")[:MAX_NICK_LEN]
        else:
            on_command(line)

# ---------------- Графический интерфейс (Kivy / Android) ----------------

try:
    from kivy.app import App
    from kivy.clock import Clock
    from kivy.core.window import Window
    from kivy.uix.boxlayout import BoxLayout
    from kivy.uix.button import Button
    from kivy.uix.gridlayout import GridLayout
    from kivy.uix.label import Label
    from kivy.uix.popup import Popup
    from kivy.uix.scrollview import ScrollView
    from kivy.uix.textinput import TextInput
    HAVE_KIVY = True
except ImportError:
    HAVE_KIVY = False

UI_QUEUE = queue.Queue()
TAG_COLORS = {
    "info": (0.35, 0.35, 0.35, 1),
    "ok": (0.08, 0.45, 0.13, 1),
    "warn": (0.72, 0.1, 0.1, 1),
    "msg": (0.05, 0.05, 0.05, 1),
    "self": (0.03, 0.32, 0.65, 1),
    "pm": (0.4, 0.08, 0.6, 1),
}


def acquire_multicast_lock():
    """Android молча отбрасывает входящие UDP-broadcast без multicast-lock."""
    if not ANDROID:
        return
    try:
        from jnius import autoclass
        ctx = autoclass("org.kivy.android.PythonActivity").mActivity
        wifi = ctx.getSystemService(ctx.WIFI_SERVICE)
        mlock = wifi.createMulticastLock("simplechat")
        mlock.setReferenceCounted(False)
        mlock.acquire()
        log("[i] Multicast-lock получен: broadcast-поиск активен", "info")
    except Exception as e:
        log(f"[!] Multicast-lock не получен ({e}) — поиск соседей может не работать", "warn")


def start_network():
    for fn in (server_loop, discovery_loop, connector_loop, mesh_maintenance_loop):
        threading.Thread(target=fn, daemon=True).start()


def auth_state():
    """Возвращает 'new' (первый запуск), 'plain' (открытый файл) или 'locked'."""
    path = get_keystore_path()
    if not os.path.exists(path):
        return "new"
    try:
        with open(path, "rb") as f:
            data = json.loads(f.read().decode("utf-8"))
        return "locked" if data.get("encrypted") else "plain"
    except Exception:
        return "plain"


if HAVE_KIVY:
    class SimpleChatApp(App):
        title = "LAN-чат (Mesh + E2EE)"

        def build(self):
            global app
            app = self
            try:
                Window.softinput_mode = "below_target"
            except Exception:
                pass
            self.chat_built = False
            return self.build_login()

        # ---------- экран входа ----------

        def build_login(self):
            mode = auth_state()
            self.login_mode = mode
            root = BoxLayout(orientation="vertical", padding=28, spacing=14)
            root.add_widget(Label(
                text="LAN-чат", bold=True, font_size="26sp",
                size_hint_y=None, height="48dp"))
            if mode == "locked":
                hint = "Файл ключей зашифрован.\nВведите мастер-пароль."
            elif mode == "new":
                hint = ("Первый запуск.\nЗадайте ник и мастер-пароль\n"
                        "(пароль можно оставить пустым).")
            else:
                hint = "Файл ключей не зашифрован.\nВведите ник."
            root.add_widget(Label(text=hint, halign="center"))
            self.nick_input = TextInput(multiline=False, hint_text="Ник",
                                        size_hint_y=None, height="46dp")
            if mode != "new":
                self.nick_input.hint_text = "Ник (тот же, что при первом запуске)"
            root.add_widget(self.nick_input)
            self.pw_input = None
            if mode in ("new", "locked"):
                self.pw_input = TextInput(multiline=False, password=True,
                                          hint_text="Мастер-пароль",
                                          size_hint_y=None, height="46dp")
                root.add_widget(self.pw_input)
            self.err_label = Label(text="", color=(0.75, 0.12, 0.12, 1),
                                   size_hint_y=None, height="28dp")
            root.add_widget(self.err_label)
            root.add_widget(Button(text="Войти", size_hint_y=None, height="54dp",
                                   on_release=self.try_login))
            self.nick_input.bind(on_text_validate=lambda i: self.pw_input.focus_set()
                                 if self.pw_input else self.try_login())
            return root

        def try_login(self, *_):
            global master_password, nick
            nick_raw = self.nick_input.text.strip().replace(" ", "_")[:MAX_NICK_LEN]
            pw = self.pw_input.text if self.pw_input else ""
            master_password = pw
            try:
                init_keystore(ask_password_cb=None)
            except ValueError as e:
                self.err_label.text = str(e)
                return
            except Exception as e:
                self.err_label.text = f"Ошибка хранилища: {e}"
                return
            nick = nick_raw or f"Гость{secrets.randbelow(9000) + 1000}"
            start_network()
            self.open_chat()

        # ---------- чат ----------

        def open_chat(self):
            self.root.clear_widgets()
            self.rows = []
            layout = BoxLayout(orientation="vertical")
            self.status_label = Label(size_hint_y=None, height="30dp",
                                      color=(0.3, 0.3, 0.3, 1), halign="left")
            self.status_label.bind(size=lambda i, s: setattr(i, "text_size", s))
            layout.add_widget(self.status_label)
            self.log_scroll = ScrollView(bar_width="4dp")
            self.log_grid = GridLayout(cols=1, size_hint_y=None,
                                       spacing=2, padding=(10, 8))
            self.log_grid.bind(minimum_height=self.log_grid.setter("height"))
            self.log_scroll.add_widget(self.log_grid)
            layout.add_widget(self.log_scroll)
            row = BoxLayout(size_hint_y=None, height="50dp",
                            spacing=8, padding=(10, 4))
            self.entry = TextInput(multiline=False, hint_text="Сообщение или /команда")
            self.entry.bind(on_text_validate=lambda i: self.on_send())
            row.add_widget(self.entry)
            row.add_widget(Button(text="▶", size_hint_x=None, width="64dp",
                                  on_release=self.on_send))
            layout.add_widget(row)
            bottom = BoxLayout(size_hint_y=None, height="50dp",
                               spacing=8, padding=(10, 8))
            bottom.add_widget(Button(text="Участники", on_release=self.show_peers))
            bottom.add_widget(Button(text="Файл", on_release=self.show_file_dialog))
            bottom.add_widget(Button(text="Справка",
                                     on_release=lambda *_: log(HELP)))
            layout.add_widget(bottom)
            self.root.add_widget(layout)
            self.chat_built = True
            self.refresh_status()
            log(f"[i] Запущено. Входящие файлы сохраняются в: {DOWNLOADS_DIR}", "ok")
            log(HELP)
            Clock.schedule_interval(self.poll_queue, 0.15)

        def refresh_status(self):
            self.status_label.text = (f"{nick}   IP {get_my_ip()}   "
                                      f"TCP {TCP_PORT}   UDP {UDP_PORT}")

        def post(self, text, tag="info"):
            UI_QUEUE.put((text, tag))

        def poll_queue(self, *_):
            new = []
            while True:
                try:
                    new.append(UI_QUEUE.get_nowait())
                except queue.Empty:
                    break
            for text, tag in new:
                self.append_log(text, tag)
            if new:
                self.log_scroll.scroll_y = 0

        def append_log(self, text, tag):
            lbl = Label(text=text, color=TAG_COLORS.get(tag, TAG_COLORS["msg"]),
                        halign="left", size_hint_y=None)
            lbl.bind(width=lambda i, w: setattr(i, "text_size", (w, None)))
            lbl.bind(texture_size=lambda i, s: setattr(i, "height", s[1]))
            self.log_grid.add_widget(lbl)
            self.rows.append(lbl)
            if len(self.rows) > 500:
                old = self.rows.pop(0)
                self.log_grid.remove_widget(old)

        def on_send(self, *_):
            text = self.entry.text.strip()
            if not text:
                return
            self.entry.text = ""
            threading.Thread(target=on_command, args=(text,), daemon=True).start()

        # ---------- участники ----------

        def peer_snapshot(self):
            rows, seen = [], set()
            with lock:
                direct_ids = {peer_ids[k] for k in peers if k in peer_ids}
                for k in sorted(peers):
                    label = nicks.get(k, "?")
                    seen.add(label)
                    rows.append((label, f"{k[0]}:{k[1]}", True))
                for oid, info in sorted(mesh_users.items(),
                                        key=lambda x: x[1]["nick"]):
                    if oid in direct_ids or info["nick"] in seen:
                        continue
                    rows.append((info["nick"],
                                 f"через соседей ({info['hops']} хоп.)", False))
            return rows

        def show_peers(self, *_):
            rows = self.peer_snapshot()
            content = BoxLayout(orientation="vertical", spacing=8, padding=10)
            if not rows:
                content.add_widget(Label(text="Пока никого не видно.\n"
                                            "Подождите пару секунд или используйте /connect.",
                                         halign="center"))
            grid = None
            if rows:
                scroll = ScrollView()
                grid = GridLayout(cols=1, size_hint_y=None, spacing=6)
                grid.bind(minimum_height=grid.setter("height"))
                for label, addr, is_direct in rows:
                    line = BoxLayout(size_hint_y=None, height="44dp", spacing=6)
                    nick_lbl = Label(
                        text=f"{label}  ({addr})" if is_direct else f"{label}",
                        halign="left")
                    nick_lbl.bind(size=lambda i, s: setattr(i, "text_size", s))
                    line.add_widget(nick_lbl)
                    line.add_widget(Button(text="ЛС", size_hint_x=None, width="58dp",
                                           on_release=lambda b, n=label: self.peer_action_pm(n)))
                    line.add_widget(Button(text="Файл", size_hint_x=None, width="68dp",
                                           on_release=lambda b, n=label: self.peer_action_file(n)))
                    line.add_widget(Button(text="Ключ", size_hint_x=None, width="68dp",
                                           on_release=lambda b, n=label: self.peer_action_key(n)))
                    grid.add_widget(line)
                scroll.add_widget(grid)
                content.add_widget(scroll)
            content.add_widget(Button(text="Закрыть", size_hint_y=None, height="44dp",
                                      on_release=lambda b: self._peers_popup.dismiss()))
            self._peers_popup = Popup(title="Участники", content=content,
                                      size_hint=(0.9, 0.8))
            self._peers_popup.open()

        def peer_action_pm(self, target):
            self._peers_popup.dismiss()
            self.entry.text = f"/pm {target} "
            self.entry.focus = True

        def peer_action_file(self, target):
            self._peers_popup.dismiss()
            self.show_file_dialog(target)

        def peer_action_key(self, target):
            self._peers_popup.dismiss()
            threading.Thread(target=on_command, args=(f"/verify {target}",),
                             daemon=True).start()

        # ---------- отправка файла ----------

        def show_file_dialog(self, nick_hint="", *_):
            content = BoxLayout(orientation="vertical", spacing=8, padding=10)
            content.add_widget(Label(text="Кому (ник):", size_hint_y=None,
                                     height="26dp", halign="left"))
            to_input = TextInput(multiline=False, text=nick_hint or "",
                                 size_hint_y=None, height="44dp")
            content.add_widget(to_input)
            content.add_widget(Label(text="Путь к файлу:", size_hint_y=None,
                                     height="26dp", halign="left"))
            path_input = TextInput(multiline=False, size_hint_y=None, height="44dp")
            content.add_widget(path_input)
            if ANDROID:
                folders = ["/sdcard/Download", DOWNLOADS_DIR]
                for folder in folders:
                    try:
                        names = sorted(os.listdir(folder))[:30]
                    except OSError:
                        continue
                    content.add_widget(Label(text=f"Папка {folder}:",
                                             size_hint_y=None, height="24dp",
                                             halign="left", color=(0.4, 0.4, 0.4, 1)))
                    grid = GridLayout(cols=2, size_hint_y=None, spacing=4)
                    grid.bind(minimum_height=grid.setter("height"))
                    for name in names:
                        grid.add_widget(Button(
                            text=name, size_hint_y=None, height="40dp",
                            on_release=lambda b, f=folder, n=name:
                            setattr(path_input, "text", os.path.join(f, n))))
                    content.add_widget(grid)
            buttons = BoxLayout(size_hint_y=None, height="48dp", spacing=8)
            buttons.add_widget(Button(
                text="Отправить",
                on_release=lambda b: self.send_file_from_dialog(to_input, path_input)))
            buttons.add_widget(Button(text="Отмена",
                                      on_release=lambda b: self._file_popup.dismiss()))
            content.add_widget(buttons)
            self._file_popup = Popup(title="Отправить файл", content=content,
                                     size_hint=(0.9, 0.85))
            self._file_popup.open()

        def send_file_from_dialog(self, to_input, path_input):
            target = to_input.text.strip()
            fpath = path_input.text.strip().strip('"')
            if not target or not fpath:
                return
            self._file_popup.dismiss()
            threading.Thread(target=on_command,
                             args=(f"/sendfile {target} {fpath}",),
                             daemon=True).start()


def main():
    global nick, app
    if HEADLESS:
        init_keystore(ask_password_cb=None)
        if not nick:
            nick = f"Node{secrets.randbelow(9000) + 1000}"
        for fn in (server_loop, discovery_loop, connector_loop, mesh_maintenance_loop):
            threading.Thread(target=fn, daemon=True).start()
        headless_cli()
        return
    if not HAVE_KIVY:
        print("Не найден Kivy. Установите: pip install kivy "
              "(на Android он входит в APK из buildozer.spec).", file=sys.stderr)
        return
    if ANDROID:
        acquire_multicast_lock()
    app = SimpleChatApp()
    app.run()


if __name__ == "__main__":
    main()
