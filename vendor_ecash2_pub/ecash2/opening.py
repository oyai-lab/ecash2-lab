from __future__ import annotations

import hashlib
import os
import struct

from nacl.public import SealedBox
from nacl.secret import SecretBox

from . import hidden, zk

R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
NAME = 32
OPEN_LEN = 8 + 32 + 32 + 32
REC_PAD = OPEN_LEN
SHARE_LEN = NAME + 1 + 32
MAX_OUT = 255

class OpenError(Exception):
    pass

def _h(tag: str, *parts: bytes) -> bytes:
    return hidden.h(tag, *parts)

def _sc(x: int):
    return zk.ak.Scalar.from_le_bytes_mod_order((x % R).to_bytes(32, "little"))

def _int(s) -> int:
    return int.from_bytes(s.to_le_bytes(), "little")

def _rand() -> int:
    return int.from_bytes(os.urandom(64), "little") % R

def _box(K: int, name: bytes) -> SecretBox:
    return SecretBox(_h("ecash2-record-key", name, K.to_bytes(32, "little")))

def seal_to(holder, msg: bytes) -> bytes:

    if isinstance(holder, tuple):
        vk, ek = holder
        k, ct = hidden._kem().encaps(ek)
        inner = hidden.PQ_MARK + ct + bytes(SecretBox(hidden._box_key(k, ct)).encrypt(msg))
        return SealedBox(hidden.x_pk(vk)).encrypt(inner)
    return SealedBox(hidden.x_pk(holder)).encrypt(msg)

def unseal_by(ed_sk64: bytes, sealed: bytes) -> bytes:
    inner = SealedBox(hidden.x_sk(ed_sk64)).decrypt(sealed)
    if inner[:1] == hidden.PQ_MARK and len(inner) > 1 + hidden.KEM_CT:
        ct = inner[1:1 + hidden.KEM_CT]
        _, dk = hidden.kem_keys(ed_sk64)
        k = hidden._kem().decaps(dk, ct)
        return SecretBox(hidden._box_key(k, ct)).decrypt(inner[1 + hidden.KEM_CT:])
    return inner

def pack_opening(o: dict) -> bytes:

    try:
        v, r, a, n = o["v"], bytes.fromhex(o["r"]), bytes.fromhex(o["acct"]), bytes.fromhex(o["n"])
    except (KeyError, ValueError, TypeError) as e:
        raise OpenError("bad opening") from e
    if type(v) is not int or not 0 <= v < 2 ** 63 or len(r) != 32 or len(a) != 32 or len(n) != 32:
        raise OpenError("bad opening")
    return struct.pack(">Q", v) + r + a + n

def unpack_opening(b: bytes) -> dict:
    if len(b) != OPEN_LEN:
        raise OpenError("bad opening length")
    v = struct.unpack(">Q", b[:8])[0]
    if v >= 2 ** 63:
        raise OpenError("bad opening amount")
    return {"v": v, "r": b[8:40].hex(), "acct": b[40:72].hex(), "n": b[72:104].hex()}

def pack_share(name: bytes, i: int, s: int) -> bytes:
    if len(name) != NAME or not 1 <= i <= 255 or not 0 <= s < R:
        raise OpenError("bad share")
    return name + bytes([i]) + s.to_bytes(32, "little")

def unpack_share(b: bytes):

    if len(b) != SHARE_LEN:
        raise OpenError("bad share length")
    s = int.from_bytes(b[NAME + 1:], "little")
    if s >= R or b[NAME] == 0:
        raise OpenError("bad share")
    return b[:NAME], b[NAME], s

def to_bytes(rec: dict) -> bytes:

    C = [bytes.fromhex(c) for c in rec["C"]]
    E = bytes.fromhex(rec["E"])
    S = [bytes.fromhex(x) for x in rec["S"]]
    m, rem = divmod(len(E) - SecretBox.NONCE_SIZE - SecretBox.MACBYTES, OPEN_LEN)
    if rem or not 1 <= m <= MAX_OUT or len(C) != rec["t"] or not 1 <= rec["t"] <= len(S) <= 255 \
            or any(len(c) != zk.PT for c in C) or any(len(x) > 0xFFFF for x in S):
        raise OpenError("record does not encode")
    out = bytes.fromhex(rec["name"]) + bytes([rec["t"], len(S), m]) + b"".join(C) + E
    return out + b"".join(struct.pack(">H", len(x)) + x for x in S)

def from_bytes(b: bytes) -> dict:

    try:
        name, t, n, m = b[:NAME], b[NAME], b[NAME + 1], b[NAME + 2]
        k = NAME + 3
        if len(name) != NAME or not 1 <= t <= n or not 1 <= m <= MAX_OUT:
            raise OpenError("bad record header")
        C = [b[k + j * zk.PT: k + (j + 1) * zk.PT] for j in range(t)]
        k += t * zk.PT
        el = SecretBox.NONCE_SIZE + SecretBox.MACBYTES + m * OPEN_LEN
        E = b[k:k + el]
        k += el
        S = []
        for _ in range(n):
            ln = struct.unpack(">H", b[k:k + 2])[0]
            S.append(b[k + 2:k + 2 + ln])
            if len(S[-1]) != ln:
                raise OpenError("record cut short")
            k += 2 + ln
    except (IndexError, struct.error) as e:
        raise OpenError("record cut short") from e
    if len(E) != el or any(len(c) != zk.PT for c in C) or k != len(b):
        raise OpenError("record length")
    return {"name": name.hex(), "t": t, "C": [c.hex() for c in C], "E": E.hex(), "S": [x.hex() for x in S]}

def _poly(coeffs: list, x: int) -> int:
    y = 0
    for a in reversed(coeffs):
        y = (y * x + a) % R
    return y

def make_record(name: bytes, openings: list, holders: list, t: int) -> dict:

    n = len(holders)
    if not (isinstance(name, bytes) and len(name) == NAME and 1 <= t <= n <= 255 and 1 <= len(openings) <= MAX_OUT):
        raise OpenError("bad record parameters")
    coeffs = [_rand() for _ in range(t)]
    body = b"".join(pack_opening(o) for o in openings)
    E = bytes(_box(coeffs[0], name).encrypt(body))
    S = [seal_to(hk, pack_share(name, i, _poly(coeffs, i))).hex() for i, hk in enumerate(holders, start=1)]
    C = [zk.pt_bytes(zk.G * _sc(a)).hex() for a in coeffs]
    return {"name": name.hex(), "t": t, "C": C, "E": E.hex(), "S": S}

def record_digest(rec: dict) -> bytes:

    return _h("ecash2-record", to_bytes(rec))

def record_bytes(rec: dict) -> int:

    return len(to_bytes(rec))

class Log:

    def __init__(self):
        self.rows = []
        self.head = b"\x00" * 32

    def _add(self, row: dict) -> dict:
        row = dict(row, prev=self.head.hex(), seq=len(self.rows))
        self.head = _h("ecash2-open-log", hidden.canon(row))
        self.rows.append(row)
        return row

    def request(self, name: bytes, to_vk: bytes, basis: bytes) -> dict:
        return self._add({"kind": "ask", "name": name.hex(), "to": to_vk.hex(), "basis": basis.hex()})

    def released(self, seq: int, i: int) -> dict:
        return self._add({"kind": "gave", "ask": seq, "i": i})

    def ask(self, seq: int):
        if not (isinstance(seq, int) and 0 <= seq < len(self.rows)):
            return None
        row = self.rows[seq]
        return row if row["kind"] == "ask" else None

    def verify(self) -> bool:
        h = b"\x00" * 32
        for k, row in enumerate(self.rows):
            if row["prev"] != h.hex() or row["seq"] != k:
                return False
            h = _h("ecash2-open-log", hidden.canon(row))
        return h == self.head

def share_ok(rec: dict, i: int, s: int) -> bool:

    try:
        acc = zk.ak.G1Point.identity()
        for j, c in enumerate(rec["C"]):
            acc = acc + zk.pt(bytes.fromhex(c)) * _sc(pow(i, j, R))
        return acc == zk.G * _sc(s)
    except (zk.ZkError, ValueError, TypeError, KeyError):
        return False

class Holder:
    def __init__(self, i: int, ed_sk64: bytes, gate: bool = True, bind_name: bool = True):
        self.i, self.sk = i, ed_sk64
        self.gate, self.bind_name = gate, bind_name

    def release(self, rec: dict, log: Log, seq: int):

        ask = log.ask(seq)
        if self.gate and (ask is None or ask["name"] != rec.get("name")):
            return None, "no log entry for this record"
        try:
            nm, i, s = unpack_share(unseal_by(self.sk, bytes.fromhex(rec["S"][self.i - 1])))
        except Exception:
            return None, "share does not unseal"
        if self.bind_name and (nm.hex() != rec.get("name") or i != self.i):
            return None, "share is not for this record"
        if not share_ok(rec, self.i, s):
            return None, "share does not match the commitments"
        to = bytes.fromhex(ask["to"]) if ask else b""
        log.released(seq, self.i) if ask else None
        out = pack_share(bytes.fromhex(rec["name"]), self.i, s)
        return (seal_to(to, out).hex() if to else out.hex()), None

def _lagrange0(xs: list) -> list:
    out = []
    for i in xs:
        num, den = 1, 1
        for j in xs:
            if j != i:
                num = num * (-j) % R
                den = den * (i - j) % R
        out.append(num * pow(den, -1, R) % R)
    return out

def open_record(rec: dict, sealed_shares: list, req_sk64: bytes, outs: list = None) -> list:

    got = {}
    for sh in sealed_shares:
        try:
            nm, i, s = unpack_share(unseal_by(req_sk64, bytes.fromhex(sh)))
        except Exception as e:
            raise OpenError("a released share does not unseal") from e
        if nm.hex() != rec["name"] or not share_ok(rec, i, s):
            raise OpenError(f"holder {i} released a bad share")
        got[i] = s
    if len(got) < rec["t"]:
        raise OpenError("fewer shares than the quorum")
    xs = sorted(got)[: rec["t"]]
    K = sum(l * got[x] for l, x in zip(_lagrange0(xs), xs)) % R
    if zk.pt_bytes(zk.G * _sc(K)).hex() != rec["C"][0]:
        raise OpenError("shares do not give the committed key")
    name = bytes.fromhex(rec["name"])
    try:
        body = _box(K, name).decrypt(bytes.fromhex(rec["E"]))
    except Exception as e:
        raise OpenError("payer at fault: the record does not decrypt under its committed key") from e
    if len(body) % OPEN_LEN or not body:
        raise OpenError("payer at fault: record length")
    try:
        ops = [unpack_opening(body[k:k + OPEN_LEN]) for k in range(0, len(body), OPEN_LEN)]
    except OpenError as e:
        raise OpenError("payer at fault: an opening does not parse") from e
    if outs is not None:
        if len(ops) != len(outs):
            raise OpenError("payer at fault: record and payment differ in outputs")
        for o, out in zip(ops, outs):
            if not hidden.disclose_ok(out, o["v"], o["r"]) or \
                    hidden.payee_tag(o["acct"], bytes.fromhex(o["n"])) != out["tag"]:
                raise OpenError("payer at fault: an opening does not match the payment")
    return ops

def key_of(rec: dict, shares: dict) -> int:

    xs = sorted(shares)[: rec["t"]]
    return sum(l * shares[x] for l, x in zip(_lagrange0(xs), xs)) % R

def digest_body(body: dict) -> bytes:
    return hashlib.sha256(hidden.canon(body)).digest()
