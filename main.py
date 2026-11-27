#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LAN-чат для Android (Kivy) без сервера с mesh-маршрутизацией,
сквозным шифрованием (E2EE), проверкой Safety Numbers,
хранилищем ключей на диске и передачей файлов.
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

from kivy.app import App
from kivy.clock import Clock
from kivy.core.window import Window
from kivy.graphics import Color, Rectangle
from kivy.metrics import dp
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.button import Button
from kivy.uix.filechooser import FileChooserListView
from kivy.uix.label import Label
from kivy.uix.popup import Popup
from kivy.uix.scrollview import ScrollView
from kivy.uix.tabbedpanel import TabbedPanel, TabbedPanelItem
from kivy.uix.textinput import TextInput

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

try:
    from android.storage import primary_external_storage_path
    from android.permissions import Permission, request_permissions
    IS_ANDROID = True
except ImportError:
    IS_ANDROID = False

TCP_PORT = int(os.environ.get("SIMPLECHAT_TCP_PORT", "51001"))
UDP_PORT = int(os.environ.get("SIMPLECHAT_UDP_PORT", "51000"))

BEACON = b"SCHAT2"
MCAST_GROUP = "239.255.77.77"
ANNOUNCE_INTERVAL = 2.5
CONNECT_INTERVAL = 2.0
MESH_PING_INTERVAL = 8.0
MESH_TIMEOUT = 25.0
DEFAULT_TTL = 6
MAX_MSG_LEN = 2000
MAX_BUF = 512 * 1024
MAX_FILE_SIZE = 10 * 1024 * 1024
FILE_CHUNK_RAW = 24 * 1024
MAX_NICK_LEN = 32
PBKDF2_ITERS = 300_000

instance_id = secrets.token_hex(8)
peers = {}
peer_meta = {}
peer_ids = {}
nicks = {}
known = {}

seen_msgs = collections.deque(maxlen=2000)
mesh_users = {}

trust_db = {}
master_password = os.environ.get("SIMPLECHAT_PASSWORD", "")
keystore_encrypted = False

incoming_files = {}
lock = threading.Lock()
ui_app = None
nick = ""
DATA_DIR = ""
DOWNLOADS_DIR = ""


def init_paths(user_data_dir):
    global DATA_DIR, DOWNLOADS_DIR
    DATA_DIR = user_data_dir
    os.makedirs(DATA_DIR, exist_ok=True)
    if IS_ANDROID:
        try:
            ext = primary_external_storage_path()
            DOWNLOADS_DIR = os.path.join(ext, "Download", "SimpleChatDownloads")
            os.makedirs(DOWNLOADS_DIR, exist_ok=True)
            return
        except Exception:
            pass
    DOWNLOADS_DIR = os.path.join(DATA_DIR, "Downloads")
    os.makedirs(DOWNLOADS_DIR, exist_ok=True)


def get_keystore_path():
    if TCP_PORT == 51001:
        return os.path.join(DATA_DIR, "keys.json")
    return os.path.join(DATA_DIR, f"keys_{TCP_PORT}.json")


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
    ordered = sorted([pub_a, pub_b])
    digest = hashlib.sha512(b"SAFETY_NUM_V1" + ordered[0] + ordered[1]).digest()
    groups = []
    for i in range(12):
        val = int.from_bytes(digest[i * 5:(i + 1) * 5], "big") % 100000
        groups.append(f"{val:05d}")
    return " ".join(groups[:6]) + "\n" + " ".join(groups[6:])


my_priv_key = b""
my_pub_key = b""


# ---------------- Хранилище ключей ----------------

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


def register_peer_key(peer_nick, pub_bytes):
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
                    f"[!] ВНИМАНИЕ: ключ {peer_nick} ИЗМЕНИЛСЯ! "
                    f"Отправка заблокирована до проверки (/verify {peer_nick})."
                )
    if changed:
        save_keystore()
    if warn_msg:
        log(warn_msg, "warn")


def get_trusted_pub_for_send(target_nick):
    with lock:
        rec = trust_db.get(target_nick)
        if rec is None:
            for info in mesh_users.values():
                if info["nick"] == target_nick and info.get("pub"):
                    pub = info["pub"]
                    break
            else:
                return None, f"Публичный ключ {target_nick} ещё не получен."
        else:
            if rec.get("conflict"):
                return None, f"Ключ {target_nick} изменился! Проверьте отпечаток."
            pub = base64.b64decode(rec["pub_b64"])
        return pub, None


# ---------------- Сетевой уровень ----------------

def log(text, tag="info"):
    if ui_app is not None:
        ui_app.post_log(text, tag)


def get_local_ipv4_list():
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
    log(f"[—] {peer_label(key)} отключился", "info")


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
    if plain_bytes.startswith(b"TXT:"):
        msg_text = plain_bytes[4:].decode("utf-8", "replace")
        log(f"[ЛС от {origin_nick}]: {msg_text}", "pm")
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
            log(f"[!] Отклонён файл от {origin_nick}: неверный размер", "warn")
            return
        safe_name = os.path.basename(fname).replace(" ", "_") or "file.bin"
        with lock:
            incoming_files[tid] = {
                "from": origin_nick,
                "name": safe_name,
                "size": fsize,
                "sha256": sha_hex,
                "total": total_chunks,
                "chunks": {},
            }
        log(f"[Файл] Входящий от {origin_nick}: «{safe_name}» ({fsize} байт)…", "pm")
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
                log(f"[!] Ошибка целостности файла «{completed_info['name']}»!", "warn")
                return
            os.makedirs(DOWNLOADS_DIR, exist_ok=True)
            out_path = os.path.join(DOWNLOADS_DIR, completed_info["name"])
            if os.path.exists(out_path):
                stem, ext = os.path.splitext(completed_info["name"])
                out_path = os.path.join(DOWNLOADS_DIR, f"{stem}_{int(time.time())}{ext}")
            with open(out_path, "wb") as f:
                f.write(assembled)
            log(f"[OK] Файл от {origin_nick} сохранён: {out_path}", "ok")


def route_packet(msg_id, ttl, hops, origin_id, origin_nick, target, payload, exclude_conn=None):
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
                    log(f"[!] Получен шифропакет от {origin_nick}, ключ неизвестен.", "warn")
                else:
                    try:
                        sender_pub = base64.b64decode(pub_b64)
                        shared = derive_shared_key(my_priv_key, sender_pub)
                        aad = f"{origin_nick}->{nick}".encode("utf-8")
                        plain = aead_decrypt(shared, base64.b64decode(payload[4:]), aad=aad)
                        handle_decrypted_payload(origin_nick, plain)
                    except Exception as e:
                        log(f"[!] Ошибка расшифровки от {origin_nick}: {e}", "warn")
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
                    log(f"[+] Подключился: {peer_label(key)}", "ok")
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
        log(f"[!] Ошибка TCP {TCP_PORT}: {e}", "warn")
        return
    while True:
        try:
            conn, _ = srv.accept()
        except OSError:
            return
        ip = conn.getpeername()[0]
        threading.Thread(target=recv_loop, args=(conn, ip, None), daemon=True).start()


def _send_discovery_beacons(udp, beacon):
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
        log(f"[!] Ошибка UDP {UDP_PORT}: {e}", "warn")
        return
    try:
        mreq = struct.pack("4s4s", socket.inet_aton(MCAST_GROUP), socket.inet_aton("0.0.0.0"))
        udp.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
    except OSError:
        pass
    beacon = (
        BEACON + b"|" + instance_id.encode() + b"|"
        + str(TCP_PORT).encode() + b"|" + nick.encode("utf-8")
    )
    last = 0.0
    while True:
        udp.settimeout(0.5)
        try:
            data, addr = udp.recvfrom(1024)
            parts = data.split(b"|")
            if (
                len(parts) == 4
                and parts[0] == BEACON
                and parts[1] != instance_id.encode()
            ):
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
    log(f"[+] Подключился к: {peer_label(key)}", "ok")
    threading.Thread(target=recv_loop, args=(conn, key[0], key), daemon=True).start()


def connector_loop():
    while True:
        with lock:
            targets = [
                key for key, pid in known.items()
                if key not in peers and pid > instance_id
            ]
        for key in targets:
            connect_now(key)
        time.sleep(CONNECT_INTERVAL)


def broadcast_message(text):
    msg_id = secrets.token_hex(6)
    route_packet(msg_id, DEFAULT_TTL, 1, instance_id, nick, "*", text)


def _send_encrypted_blob(to_nick, plain_bytes):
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
    return f"[ЛС -> {to_nick}] {nick}: {text}", "pm"


def send_file_encrypted(to_nick, filepath):
    if not os.path.isfile(filepath):
        log(f"[!] Файл не найден: {filepath}", "warn")
        return
    fsize = os.path.getsize(filepath)
    if fsize > MAX_FILE_SIZE:
        log(f"[!] Файл больше 10 МБ ({fsize} байт).", "warn")
        return
    _, err = get_trusted_pub_for_send(to_nick)
    if err:
        log(f"[!] {err}", "warn")
        return
    with open(filepath, "rb") as f:
        data = f.read()
    sha_hex = hashlib.sha256(data).hexdigest()
    fname = os.path.basename(filepath).replace(":", "")
    tid = secrets.token_hex(6)
    chunks = [data[i:i + FILE_CHUNK_RAW] for i in range(0, len(data), FILE_CHUNK_RAW)] or [b""]
    meta = f"FILE_META:{tid}:{len(data)}:{sha_hex}:{len(chunks)}:{fname}".encode("utf-8")
    ok, err = _send_encrypted_blob(to_nick, meta)
    if not ok:
        log(f"[!] {err}", "warn")
        return
    log(f"[Файл] Отправка «{fname}» ({len(data)} байт) -> {to_nick}…", "pm")
    for idx, ch in enumerate(chunks):
        header = f"FILE_CHUNK:{tid}:{idx}:".encode("ascii")
        ok, err = _send_encrypted_blob(to_nick, header + ch)
        if not ok:
            log(f"[!] Ошибка чанка {idx}: {err}", "warn")
            return
        time.sleep(0.015)
    log(f"[OK] Файл «{fname}» отправлен -> {to_nick}.", "ok")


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
            return None, f"Ключ для «{target_nick}» не найден."
        cur_b64 = rec.get("new_pub_b64") if rec.get("conflict") else rec["pub_b64"]
        their_pub = base64.b64decode(cur_b64)
        sn = compute_safety_number(my_pub_key, their_pub)
        status = (
            "КОНФЛИКТ КЛЮЧА!"
            if rec.get("conflict")
            else ("Подтверждён" if rec.get("verified") else "Запомнен (TOFU)")
        )
        return f"Участник: {target_nick}\nСтатус: {status}\n\nSafety Number:\n{sn}", None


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
        return True, f"[OK] Ключ {target_nick} подтверждён."


def forget_peer_key(target_nick):
    with lock:
        if target_nick not in trust_db:
            return False, f"Ключ для «{target_nick}» не найден."
        del trust_db[target_nick]
        save_keystore()
        return True, f"[i] Ключ {target_nick} удалён."


HELP_TEXT = (
    "Команды:\n"
    "/connect <ip>[:порт] — подключиться вручную\n"
    "/pm <ник> <текст> — зашифрованное ЛС\n"
    "/verify <ник> — Safety Number\n"
    "/trust <ник> — подтвердить ключ\n"
    "/forget <ник> — удалить ключ\n"
    "/keys — список ключей"
)


def handle_command(msg):
    if msg == "/help":
        log(HELP_TEXT, "info")
    elif msg.startswith("/connect"):
        parts = msg.split(maxsplit=1)
        if len(parts) < 2:
            log("[i] Формат: /connect <ip>[:порт]", "warn")
            return
        key = parse_addr(parts[1].strip())
        if key is None:
            log("[i] Неверный адрес", "warn")
            return
        threading.Thread(target=connect_now, args=(key,), daemon=True).start()
    elif msg.startswith("/pm "):
        parts = msg.split(maxsplit=2)
        if len(parts) < 3 or not parts[2].strip():
            log("[i] Формат: /pm <ник> <текст>", "warn")
            return
        out, tag = send_private(parts[1].strip(), parts[2].strip())
        log(out, tag)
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
        enc_state = "PBKDF2-SHA256" if keystore_encrypted else "Открытый JSON"
        log(f"Хранилище [{enc_state}]: {get_keystore_path()}", "info")
        if not items:
            log("  (ключей пока нет)", "info")
        for u, r in items:
            st = "КОНФЛИКТ" if r.get("conflict") else ("Проверен" if r.get("verified") else "TOFU")
            log(f"  • {u}: {st} ({r['pub_b64'][:16]}…)", "info")
    else:
        broadcast_message(msg)
        log(f"{nick}: {msg}", "self")


# ---------------- Kivy UI ----------------

TAG_COLORS = {
    "info": "555555",
    "ok": "1b5e20",
    "warn": "b71c1c",
    "msg": "111111",
    "self": "0d47a1",
    "pm": "4a148c",
}


class SimpleChatKivyApp(App):
    def build(self):
        global ui_app
        ui_app = self
        Window.softinput_mode = "below_target"
        self.log_queue = queue.Queue()
        self.selected_peer = None
        self.network_started = False
        init_paths(self.user_data_dir)
        if IS_ANDROID:
            try:
                request_permissions([
                    Permission.INTERNET,
                    Permission.ACCESS_NETWORK_STATE,
                    Permission.ACCESS_WIFI_STATE,
                    Permission.CHANGE_WIFI_MULTICAST_STATE,
                    Permission.READ_EXTERNAL_STORAGE,
                    Permission.WRITE_EXTERNAL_STORAGE,
                ])
            except Exception:
                pass

        root = BoxLayout(orientation="vertical", padding=dp(6), spacing=dp(6))
        with root.canvas.before:
            Color(0.96, 0.96, 0.97, 1)
            self.bg_rect = Rectangle(size=root.size, pos=root.pos)
        root.bind(size=self._update_bg, pos=self._update_bg)

        # Верхняя панель статуса
        top_bar = BoxLayout(size_hint_y=None, height=dp(36), spacing=dp(6))
        self.status_lbl = Label(
            text="Инициализация…",
            color=(0.2, 0.2, 0.2, 1),
            font_size="12sp",
            halign="left",
            valign="middle",
        )
        self.status_lbl.bind(size=self.status_lbl.setter("text_size"))
        menu_btn = Button(text="Меню", size_hint_x=None, width=dp(80))
        menu_btn.bind(on_release=self.open_menu_popup)
        top_bar.add_widget(self.status_lbl)
        top_bar.add_widget(menu_btn)
        root.add_widget(top_bar)

        # Вкладки: Чат и Участники
        self.tabs = TabbedPanel(do_default_tab=False, tab_height=dp(38))

        # --- Вкладка 1: Чат ---
        chat_tab = TabbedPanelItem(text="Чат")
        chat_box = BoxLayout(orientation="vertical", padding=dp(4), spacing=dp(6))
        self.scroll = ScrollView(do_scroll_x=False)
        self.chat_lbl = Label(
            text="",
            markup=True,
            size_hint_y=None,
            font_size="14sp",
            halign="left",
            valign="top",
            padding=(dp(6), dp(6)),
        )
        self.chat_lbl.bind(width=lambda inst, w: setattr(inst, "text_size", (w, None)))
        self.chat_lbl.bind(texture_size=lambda inst, ts: setattr(inst, "height", ts[1]))
        self.scroll.add_widget(self.chat_lbl)
        chat_box.add_widget(self.scroll)

        input_row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
        self.msg_input = TextInput(
            hint_text="Сообщение или /команда…",
            multiline=False,
            font_size="15sp",
        )
        self.msg_input.bind(on_text_validate=self.on_send_pressed)
        send_btn = Button(text="Отпр.", size_hint_x=None, width=dp(80))
        send_btn.bind(on_release=self.on_send_pressed)
        input_row.add_widget(self.msg_input)
        input_row.add_widget(send_btn)
        chat_box.add_widget(input_row)
        chat_tab.add_widget(chat_box)
        self.tabs.add_widget(chat_tab)

        # --- Вкладка 2: Участники ---
        self.peers_tab = TabbedPanelItem(text="Участники (0)")
        peers_box = BoxLayout(orientation="vertical", padding=dp(4), spacing=dp(6))
        peers_scroll = ScrollView(do_scroll_x=False)
        self.peers_container = BoxLayout(orientation="vertical", size_hint_y=None, spacing=dp(4))
        self.peers_container.bind(minimum_height=self.peers_container.setter("height"))
        peers_scroll.add_widget(self.peers_container)
        peers_box.add_widget(peers_scroll)

        actions_row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
        btn_pm = Button(text="ЛС")
        btn_pm.bind(on_release=self.action_pm_selected)
        btn_file = Button(text="Файл")
        btn_file.bind(on_release=self.action_file_selected)
        btn_key = Button(text="Ключ")
        btn_key.bind(on_release=self.action_verify_selected)
        actions_row.add_widget(btn_pm)
        actions_row.add_widget(btn_file)
        actions_row.add_widget(btn_key)
        peers_box.add_widget(actions_row)
        self.peers_tab.add_widget(peers_box)
        self.tabs.add_widget(self.peers_tab)

        root.add_widget(self.tabs)
        Clock.schedule_once(lambda dt: self.startup_flow(), 0.2)
        Clock.schedule_interval(self.ui_tick, 0.25)
        return root

    def _update_bg(self, instance, value):
        self.bg_rect.pos = instance.pos
        self.bg_rect.size = instance.size

    def post_log(self, text, tag="info"):
        self.log_queue.put((text, tag))

    def _escape_markup(self, s):
        return s.replace("&", "&amp;").replace("[", "&bl;").replace("]", "&br;")

    def ui_tick(self, dt):
        updated = False
        while True:
            try:
                text, tag = self.log_queue.get_nowait()
            except queue.Empty:
                break
            color = TAG_COLORS.get(tag, "111111")
            safe = self._escape_markup(text)
            line = f"[color=#{color}]{safe}[/color]\n"
            self.chat_lbl.text += line
            updated = True
        if updated:
            self.scroll.scroll_y = 0
        if self.network_started:
            self.refresh_peers_ui()

    def update_status(self):
        enc = "PBKDF2" if keystore_encrypted else "Открыт"
        self.status_lbl.text = f"{nick} | IP: {get_my_ip()} | TCP:{TCP_PORT} | Ключи:{enc}"

    # ---------------- Стартовая инициализация ----------------

    def startup_flow(self):
        global my_priv_key, my_pub_key, trust_db, master_password, keystore_encrypted
        path = get_keystore_path()
        if not os.path.exists(path):
            my_priv_key, my_pub_key = generate_x25519_keypair()
            self.ask_text_popup(
                "Создание ключей",
                "Задайте мастер-пароль (или оставьте пустым):",
                password=True,
                on_ok=self._on_new_keystore_pw,
            )
            return
        with open(path, "rb") as f:
            data = json.loads(f.read().decode("utf-8"))
        if data.get("encrypted"):
            keystore_encrypted = True
            self._unlock_encrypted_keystore(data)
        else:
            keystore_encrypted = False
            my_priv_key = base64.b64decode(data["priv_b64"])
            my_pub_key = pub_from_priv(my_priv_key)
            trust_db = data.get("peers", {})
            self.ask_nickname()

    def _on_new_keystore_pw(self, pw):
        global master_password
        master_password = pw.strip()
        save_keystore()
        self.ask_nickname()

    def _unlock_encrypted_keystore(self, data):
        salt = base64.b64decode(data["salt_b64"])
        blob = base64.b64decode(data["blob_b64"])

        def try_pw(pw):
            global my_priv_key, my_pub_key, trust_db, master_password
            try:
                k = _derive_storage_key(pw, salt)
                plain = aead_decrypt(k, blob, aad=b"simplechat-keystore-v1")
                inner = json.loads(plain.decode("utf-8"))
                master_password = pw
                my_priv_key = base64.b64decode(inner["priv_b64"])
                my_pub_key = pub_from_priv(my_priv_key)
                trust_db = inner.get("peers", {})
                self.ask_nickname()
            except Exception:
                self.ask_text_popup(
                    "Ошибка пароля",
                    "Неверный мастер-пароль. Введите снова:",
                    password=True,
                    on_ok=try_pw,
                )

        if master_password:
            try_pw(master_password)
        else:
            self.ask_text_popup(
                "Разблокировка ключей",
                "Введите мастер-пароль от хранилища ключей:",
                password=True,
                on_ok=try_pw,
            )

    def ask_nickname(self):
        env_nick = os.environ.get("SIMPLECHAT_NICK", "").strip()
        if env_nick:
            self._finish_startup(env_nick)
            return
        self.ask_text_popup(
            "Ваш ник",
            "Введите имя в сети:",
            password=False,
            on_ok=self._finish_startup,
        )

    def _finish_startup(self, raw_name):
        global nick
        clean = raw_name.strip().replace(" ", "_")[:MAX_NICK_LEN]
        nick = clean or f"Android{secrets.randbelow(9000) + 1000}"
        for fn in (server_loop, discovery_loop, connector_loop, mesh_maintenance_loop):
            threading.Thread(target=fn, daemon=True).start()
        self.network_started = True
        self.update_status()
        log(f"[OK] Запущено. Загрузки: {DOWNLOADS_DIR}", "ok")
        log(HELP_TEXT, "info")

    # ---------------- Всплывающие окна ----------------

    def ask_text_popup(self, title, prompt, password=False, on_ok=None):
        box = BoxLayout(orientation="vertical", padding=dp(10), spacing=dp(8))
        lbl = Label(text=prompt, size_hint_y=None, height=dp(40))
        inp = TextInput(multiline=False, password=password, size_hint_y=None, height=dp(42))
        btn_row = BoxLayout(size_hint_y=None, height=dp(42), spacing=dp(8))
        ok_btn = Button(text="OK")
        btn_row.add_widget(ok_btn)
        box.add_widget(lbl)
        box.add_widget(inp)
        box.add_widget(btn_row)
        popup = Popup(
            title=title,
            content=box,
            size_hint=(0.9, None),
            height=dp(190),
            auto_dismiss=False,
        )

        def submit(*_):
            val = inp.text
            popup.dismiss()
            if on_ok:
                on_ok(val)

        ok_btn.bind(on_release=submit)
        inp.bind(on_text_validate=submit)
        popup.open()

    def open_menu_popup(self, *_):
        box = BoxLayout(orientation="vertical", padding=dp(10), spacing=dp(8))
        popup = Popup(title="Меню", content=box, size_hint=(0.85, None), height=dp(290))

        def add_item(title, callback):
            b = Button(text=title, size_hint_y=None, height=dp(44))
            b.bind(on_release=lambda *_: (popup.dismiss(), callback()))
            box.add_widget(b)

        add_item("Подключиться по IP…", self.prompt_connect)
        add_item("Список ключей (/keys)", lambda: handle_command("/keys"))
        add_item("Сменить мастер-пароль…", self.prompt_change_password)
        add_item("Справка (/help)", lambda: log(HELP_TEXT, "info"))
        add_item("Закрыть меню", lambda: None)
        popup.open()

    def prompt_connect(self):
        self.ask_text_popup(
            "Подключиться вручную",
            "Введите IP (например 192.168.1.15 или 192.168.1.15:51001):",
            on_ok=lambda addr: handle_command(f"/connect {addr.strip()}") if addr.strip() else None,
        )

    def prompt_change_password(self):
        def on_pw(pw):
            global master_password
            master_password = pw.strip()
            save_keystore()
            self.update_status()
            log("[OK] Настройки мастер-пароля обновлены.", "ok")

        self.ask_text_popup(
            "Мастер-пароль",
            "Новый пароль (пусто — без пароля):",
            password=True,
            on_ok=on_pw,
        )

    # ---------------- Взаимодействие в чате и списке ----------------

    def on_send_pressed(self, *_):
        msg = self.msg_input.text.strip()
        if not msg:
            return
        self.msg_input.text = ""
        if len(msg) > MAX_MSG_LEN:
            log(f"[!] Максимум {MAX_MSG_LEN} символов.", "warn")
            return
        handle_command(msg)

    def _badge_for(self, u_nick):
        rec = trust_db.get(u_nick)
        if not rec:
            return "[?]"
        if rec.get("conflict"):
            return "[!]"
        if rec.get("verified"):
            return "[OK]"
        return "[TOFU]"

    def refresh_peers_ui(self):
        items = []
        with lock:
            direct_by_id = {pid: key for key, pid in peer_ids.items()}
            for pid, key in sorted(direct_by_id.items(), key=lambda x: nicks.get(x[1], "")):
                u_nick = nicks.get(key, "?")
                items.append((u_nick, f"{self._badge_for(u_nick)} {u_nick} ({key[0]}:{key[1]})"))
            for uid, info in sorted(mesh_users.items(), key=lambda x: x[1]["nick"]):
                if uid not in direct_by_id and uid != instance_id:
                    u_nick = info["nick"]
                    items.append((u_nick, f"{self._badge_for(u_nick)} {u_nick} [сеть, {info['hops']} прыж.]"))

        self.peers_tab.text = f"Участники ({len(items)})"
        current_signature = [(u, t, u == self.selected_peer) for u, t in items]
        if getattr(self, "_last_peers_sig", None) == current_signature:
            return
        self._last_peers_sig = current_signature
        self.peers_container.clear_widgets()
        for u_nick, label_text in items:
            is_sel = u_nick == self.selected_peer
            btn = Button(
                text=label_text,
                size_hint_y=None,
                height=dp(44),
                background_color=(0.2, 0.5, 0.85, 1) if is_sel else (0.35, 0.35, 0.38, 1),
            )
            btn.bind(on_release=lambda inst, u=u_nick: self.select_peer(u))
            self.peers_container.add_widget(btn)

    def select_peer(self, u_nick):
        self.selected_peer = u_nick
        self._last_peers_sig = None
        self.refresh_peers_ui()

    def action_pm_selected(self, *_):
        if not self.selected_peer:
            log("[i] Сначала выберите участника во вкладке «Участники».", "warn")
            return
        self.tabs.switch_to(self.tabs.tab_list[1])
        self.msg_input.text = f"/pm {self.selected_peer} "
        self.msg_input.focus = True

    def action_verify_selected(self, *_):
        if not self.selected_peer:
            log("[i] Выберите участника в списке.", "warn")
            return
        target = self.selected_peer
        info, err = format_verify_info(target)
        if err:
            log(f"[!] {err}", "warn")
            return
        box = BoxLayout(orientation="vertical", padding=dp(10), spacing=dp(8))
        lbl = Label(text=info, halign="center", valign="middle")
        lbl.bind(size=lbl.setter("text_size"))
        row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(8))
        btn_trust = Button(text="Подтвердить")
        btn_forget = Button(text="Удалить")
        btn_close = Button(text="Закрыть")
        row.add_widget(btn_trust)
        row.add_widget(btn_forget)
        row.add_widget(btn_close)
        box.add_widget(lbl)
        box.add_widget(row)
        popup = Popup(title="Проверка ключа", content=box, size_hint=(0.92, None), height=dp(260))
        btn_trust.bind(on_release=lambda *_: (popup.dismiss(), handle_command(f"/trust {target}")))
        btn_forget.bind(on_release=lambda *_: (popup.dismiss(), handle_command(f"/forget {target}")))
        btn_close.bind(on_release=popup.dismiss)
        popup.open()

    def action_file_selected(self, *_):
        if not self.selected_peer:
            log("[i] Выберите получателя в списке участников.", "warn")
            return
        target = self.selected_peer
        start_dir = "/sdcard" if os.path.exists("/sdcard") else os.path.expanduser("~")
        box = BoxLayout(orientation="vertical", padding=dp(8), spacing=dp(6))
        chooser = FileChooserListView(path=start_dir)
        row = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(8))
        btn_send = Button(text="Отправить")
        btn_cancel = Button(text="Отмена")
        row.add_widget(btn_send)
        row.add_widget(btn_cancel)
        box.add_widget(chooser)
        box.add_widget(row)
        popup = Popup(title=f"Файл для {target} (до 10 МБ)", content=box, size_hint=(0.95, 0.85))

        def do_send(*_):
            if chooser.selection:
                fpath = chooser.selection[0]
                popup.dismiss()
                self.tabs.switch_to(self.tabs.tab_list[1])
                threading.Thread(
                    target=send_file_encrypted, args=(target, fpath), daemon=True
                ).start()

        btn_send.bind(on_release=do_send)
        btn_cancel.bind(on_release=popup.dismiss)
        popup.open()


if __name__ == "__main__":
    SimpleChatKivyApp().run()
