import ctypes
import os

import py_arkworks_bls12381 as ak

DST_SIG = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
DST_POP = b"BLS_POP_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
G1 = ak.G1Point()
_ID1 = ak.G1Point.identity().to_compressed_bytes()
_ID2 = ak.G2Point.identity().to_compressed_bytes()
_pk_cache: dict = {}
_HERE = os.path.dirname(os.path.abspath(__file__))
_lib = None
_fast = os.environ.get("ECASH2_BLST", "") == "1"
_fk_cache: dict = {}
REFUSE_IDENTITY = True

class BadKey(Exception):
    pass

def _hash(dst: bytes, msg: bytes):

    return ak.G2Point.hash_to_curve(msg=msg, dst=dst)

def lib():
    global _lib
    if _lib is None:
        L = ctypes.CDLL(os.environ.get("ECASH2_BLSFAST") or
                        os.path.join(_HERE, "..", "native", "blsfast", "target", "release", "libblsfast.so"))
        p, n = ctypes.c_char_p, ctypes.c_size_t
        for f, a in (("bf_key", [p, p]), ("bf_verify", [n, p, p, n, p, n, p]), ("bf_aggregate", [n, p, p]),
                     ("bf_sign", [p, p, n, p, n, p]), ("bf_range", [n, ctypes.POINTER(ctypes.c_uint64), p, n, p]),
                     ("bf_decode", [n, p, p]), ("bf_balance", [p, n, n, n, p, p, p, n]),
                     ("bf_verify_many", [n, p, p, n, ctypes.POINTER(ctypes.c_uint64), p, n, p, p]),
                     ("bf_range_prove", [p, n, n, p, ctypes.POINTER(ctypes.c_uint64), p, n, p, p, n])):
            getattr(L, f).argtypes, getattr(L, f).restype = a, ctypes.c_int32
        _lib = L
    return _lib

def use_blst(on: bool) -> None:

    global _fast
    if on:
        lib()
    _fast = on

def blst_on() -> bool:
    return _fast

def _ret(r: int) -> bool:
    if r < 0:
        raise RuntimeError("blsfast failed")
    return r == 1

def _fkey(pk: bytes) -> bytes:
    k = _fk_cache.get(pk)
    if k is None:
        out = ctypes.create_string_buffer(96)
        if not isinstance(pk, bytes) or len(pk) != 48 or not _ret(lib().bf_key(pk, out)):
            raise BadKey("public key does not decode, or is the identity")
        k = _fk_cache[pk] = out.raw
    return k

def _fverify(pks: list, dst: bytes, msg: bytes, sig: bytes) -> bool:
    try:
        ks = b"".join(_fkey(k) for k in pks)
    except BadKey:
        return False
    if not isinstance(sig, bytes) or len(sig) != 96:
        return False
    return _ret(lib().bf_verify(len(pks), ks, dst, len(dst), msg, len(msg), sig))

def _fsign(sk, dst: bytes, msg: bytes) -> bytes:
    out = ctypes.create_string_buffer(96)
    if not _ret(lib().bf_sign(bytes(sk.to_be_bytes()), dst, len(dst), msg, len(msg), out)):
        raise ValueError("secret key out of range")
    return out.raw

def keygen():

    sk = ak.Scalar(int.from_bytes(os.urandom(48), "big") % (R - 1) + 1)
    pk = (G1 * sk).to_compressed_bytes()
    return sk, pk, pop_prove(sk, pk)

def pop_prove(sk, pk: bytes) -> bytes:
    if _fast:
        return _fsign(sk, DST_POP, pk)
    return (_hash(DST_POP, pk) * sk).to_compressed_bytes()

def decode_pk(pk: bytes):

    p = _pk_cache.get(pk)
    if p is None:
        if pk == _ID1:
            raise BadKey("identity public key")
        try:
            p = ak.G1Point.from_compressed_bytes(pk)
        except Exception as e:
            raise BadKey(f"public key does not decode: {e}")
        if REFUSE_IDENTITY and p == ak.G1Point.identity():
            raise BadKey("identity public key")
        _pk_cache[pk] = p
    return p

def decode_sig(sig: bytes):
    if sig == _ID2:
        raise BadKey("identity signature")
    try:
        p = ak.G2Point.from_compressed_bytes(sig)
    except Exception as e:
        raise BadKey(f"signature does not decode: {e}")
    if REFUSE_IDENTITY and p == ak.G2Point.identity():
        raise BadKey("identity signature")
    return p

def pop_ok(pk: bytes, pop: bytes) -> bool:
    if _fast:
        return _fverify([pk], DST_POP, pk, pop)
    try:
        p, s = decode_pk(pk), decode_sig(pop)
    except BadKey:
        return False
    return ak.GT.pairing(p, _hash(DST_POP, pk)) == ak.GT.pairing(G1, s)

def sign(sk, msg: bytes) -> bytes:
    if _fast:
        return _fsign(sk, DST_SIG, msg)
    return (_hash(DST_SIG, msg) * sk).to_compressed_bytes()

def verify(pk: bytes, msg: bytes, sig: bytes) -> bool:
    if _fast:
        return _fverify([pk], DST_SIG, msg, sig)
    try:
        p, s = decode_pk(pk), decode_sig(sig)
    except BadKey:
        return False
    return ak.GT.pairing(p, _hash(DST_SIG, msg)) == ak.GT.pairing(G1, s)

def verify_many(items: list) -> list:

    items = list(items)
    if _fast and len(items) > 1:
        try:
            ks = b"".join(_fkey(k) for k, _, _ in items)
            if all(isinstance(m, bytes) for _, m, _ in items) and \
                    all(isinstance(s, bytes) and len(s) == 96 for _, _, s in items):
                ms = b"".join(m for _, m, _ in items)
                lens = (ctypes.c_uint64 * len(items))(*[len(m) for _, m, _ in items])
                sigs = b"".join(s for _, _, s in items)
                if _ret(lib().bf_verify_many(len(items), ks, DST_SIG, len(DST_SIG), lens, ms, len(ms), sigs,
                                             os.urandom(8 * len(items)))):
                    return [True] * len(items)
        except BadKey:
            pass
    return [verify(k, m, s) for k, m, s in items]

def aggregate(sigs: list) -> bytes:

    if _fast and sigs:
        out = ctypes.create_string_buffer(96)
        if not all(isinstance(x, bytes) and len(x) == 96 for x in sigs) or \
                not _ret(lib().bf_aggregate(len(sigs), b"".join(sigs), out)):
            raise BadKey("a signature does not decode, or is the identity")
        return out.raw
    acc = None
    for s in sigs:
        p = decode_sig(s)
        acc = p if acc is None else acc + p
    return acc.to_compressed_bytes()

def fast_aggregate_verify(pks: list, msg: bytes, agg: bytes) -> bool:

    if not pks:
        return False
    if _fast:
        return _fverify(pks, DST_SIG, msg, agg)
    try:
        acc = None
        for k in pks:
            p = decode_pk(k)
            acc = p if acc is None else acc + p
        s = decode_sig(agg)
    except BadKey:
        return False
    return ak.GT.pairing(acc, _hash(DST_SIG, msg)) == ak.GT.pairing(G1, s)

def rogue_key(target_pks: list):

    r = ak.Scalar(int.from_bytes(os.urandom(48), "big") % (R - 1) + 1)
    acc = G1 * r
    for k in target_pks:
        acc = acc + (decode_pk(k) * ak.Scalar(R - 1))
    return acc.to_compressed_bytes(), r
