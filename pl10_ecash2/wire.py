"""pl10 links: how control, wallet and nodes reach a node.

One request per connection: a frame is a 4-byte length, a 32-byte HMAC-SHA256 of the payload under the run key, and
the payload (a pickle). The MAC is checked before the payload is unpickled, so only holders of the run key can make a
node unpickle anything (every process of one run is the lab's own; C.4-style trust, stated in README_pl10.md).

Silence. Every failure to reach a node or to get its reply in time (refused connection, reset, timeout, a bad or
missing frame) is LinkDown, and SeatProxy turns LinkDown into eCash 2's own Silent(seat). So a killed process
(mode 1.5) and a cut network (modes 2, 2.5, 3) reach the eCash 2 code exactly as eCash 2 names a node that does not
answer; nothing in the eCash 2 code is told why.
"""
from __future__ import annotations

import hashlib
import hmac
import os
import pickle
import socket
import struct
import threading

from ecash2.core import Silent

FRAME_MAX = 64 * 1024 * 1024


class LinkDown(Exception):
    """The node could not be reached, or did not answer in time."""


def _read(sock, n: int) -> bytes:
    buf = b""
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise EOFError("connection closed")
        buf += chunk
    return buf


def send_frame(sock, key: bytes, obj) -> None:
    data = pickle.dumps(obj, protocol=5)
    sock.sendall(struct.pack(">I", len(data)) + hmac.new(key, data, hashlib.sha256).digest() + data)


def recv_frame(sock, key: bytes):
    n = struct.unpack(">I", _read(sock, 4))[0]
    if n > FRAME_MAX:
        raise ValueError("frame too large")
    mac = _read(sock, 32)
    data = _read(sock, n)
    if not hmac.compare_digest(mac, hmac.new(key, data, hashlib.sha256).digest()):
        raise ValueError("bad frame MAC")                 # nothing unauthenticated is unpickled
    return pickle.loads(data)


class TcpLink:
    def __init__(self, addr, key: bytes):
        self.addr, self.key = (str(addr[1]), int(addr[2])), key

    def call(self, msg, timeout: float):
        try:
            with socket.create_connection(self.addr, timeout=timeout) as s:
                s.settimeout(timeout)
                send_frame(s, self.key, msg)
                kind, val = recv_frame(s, self.key)
        except (OSError, EOFError, ValueError, struct.error) as e:
            raise LinkDown(f"{self.addr[0]}:{self.addr[1]}: {type(e).__name__}") from None
        if kind == "err":
            raise val
        return val


INPROC: dict = {}       # mode 1: service id -> NodeService, in this process


class InprocLink:
    """Mode 1: the same request and reply, copied through pickle as the wire would, without a socket. The call runs
    on its own thread and is abandoned after `timeout`, as a TCP call would be."""

    def __init__(self, addr):
        self.sid = addr[1]

    def call(self, msg, timeout: float):
        svc = INPROC.get(self.sid)
        if svc is None:
            raise LinkDown(f"inproc:{self.sid}: no such service")
        box = {}
        req = pickle.loads(pickle.dumps(msg, protocol=5))

        def run():
            box["out"] = pickle.dumps(svc.handle(req), protocol=5)
        t = threading.Thread(target=run, daemon=True)
        t.start()
        t.join(timeout)
        if "out" not in box:
            raise LinkDown(f"inproc:{self.sid}: no reply in {timeout} s")
        kind, val = pickle.loads(box["out"])
        if kind == "err":
            raise val
        return val


class RelayLink:
    """Remote start: a node on another machine, reached through that machine's host agent
    (hostagent.py), which listens on ONE port and forwards each framed request to the named node on its own
    127.0.0.1. Address ("relay", agent_ip, agent_port, node_name). A process on the agent's own machine (env
    PL10_SELF_AGENT = "ip:port") reaches its agent on 127.0.0.1. Any failure is LinkDown, as for TcpLink."""

    def __init__(self, addr, key: bytes):
        ip, port, self.name, self.key = str(addr[1]), int(addr[2]), str(addr[3]), key
        if os.environ.get("PL10_SELF_AGENT") == f"{ip}:{port}":
            ip = "127.0.0.1"
        self.addr = (ip, port)

    def call(self, msg, timeout: float):
        try:
            with socket.create_connection(self.addr, timeout=timeout) as s:
                s.settimeout(timeout + 0.5)
                send_frame(s, self.key, ("fwd", self.name, msg, float(timeout)))
                kind, val = recv_frame(s, self.key)
        except (OSError, EOFError, ValueError, struct.error) as e:
            raise LinkDown(f"relay {self.addr[0]}:{self.addr[1]}/{self.name}: {type(e).__name__}") from None
        if kind == "down":
            raise LinkDown(f"relay {self.addr[0]}:{self.addr[1]}/{self.name}: {val}")
        if kind == "err":
            raise val
        return val


def link_for(addr, key: bytes):
    if addr[0] == "tcp":
        return TcpLink(addr, key)
    if addr[0] == "relay":
        return RelayLink(addr, key)
    if addr[0] == "inproc":
        return InprocLink(addr)
    raise ValueError(f"unknown address {addr!r}")


class SeatProxy:
    """Stands in, at the caller, for the Checker of `seat` that lives in the node at `addr`. Only the Checker's
    protocol methods are reachable (the node enforces the same list); its keys and memory are not."""

    METHODS = ("sign", "accept", "approve", "consume", "query", "abandon", "recommit", "note_delivery",
               "sign_ring", "sign_lapse",
               "echo_pull")                    # pass_digests: a differing body pulled by its digest      # ring settlement (ecash2 d2b6d52b, Params.ring_settle)

    def __init__(self, seat: str, addr, caller, timeout: float):
        self.__dict__.update(seat=seat, _addr=tuple(addr), _caller=caller, _timeout=timeout, _keys=None)

    def _call(self, msg, timeout=None):
        try:
            return self._caller(self._addr, msg, timeout or self._timeout)
        except LinkDown:
            raise Silent(self.seat) from None

    def _remote(self, name):
        def f(*a, **k):
            return self._call(("call", self.seat, name, a, k))
        f.__name__ = name
        return f

    def __getattr__(self, name):
        if name in SeatProxy.METHODS:
            return self._remote(name)
        if name in ("vk", "bpk", "bpop"):
            if self._keys is None:
                self.__dict__["_keys"] = self._call(("keys", self.seat))
            return dict(zip(("vk", "bpk", "bpop"), self._keys))[name]
        if name == "behavior":          # what a caller that reads it sees: a node it cannot reach is silent
            try:
                return self._call(("behavior", self.seat))
            except Silent:
                return "silent"
        raise AttributeError(name)

    def __setattr__(self, name, value):
        raise AttributeError("a remote seat is not set from the caller")
