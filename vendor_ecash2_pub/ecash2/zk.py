import hashlib
import os

import ctypes

import py_arkworks_bls12381 as ak

from . import bls

G = ak.G1Point()
H = ak.G1Point.hash_to_curve(msg=b"H", dst=b"ecash2-pedersen-H-v1")
ZERO = ak.Scalar(0)
ONE = ak.Scalar(1)
PT = 48
SC = 32
IDENTITY = ak.G1Point.identity().to_compressed_bytes()
LEVER_A = True
ONE_IDENTITY = True

class ZkError(Exception):
    pass

def rand_scalar() -> "ak.Scalar":
    return ak.Scalar.from_le_bytes_mod_order(os.urandom(64))

def sc(x: int) -> "ak.Scalar":
    if not 0 <= x < 2 ** 255:
        raise ZkError("scalar out of range")
    return ak.Scalar.from_le_bytes_mod_order(x.to_bytes(32, "little"))

def hs(tag: bytes, *parts) -> "ak.Scalar":

    h = hashlib.sha512()
    for p in (tag,) + parts:
        h.update(len(p).to_bytes(4, "big"))
        h.update(p)
    return ak.Scalar.from_le_bytes_mod_order(h.digest())

def pt_bytes(P) -> bytes:
    return P.to_compressed_bytes()

def pt(b: bytes):

    if not isinstance(b, (bytes, bytearray)) or len(b) != PT or ONE_IDENTITY and b[0] & 0x40 and bytes(b) != IDENTITY:
        raise ZkError("bad point encoding")
    try:
        return ak.G1Point.from_compressed_bytes(bytes(b))
    except Exception as e:
        raise ZkError("point not on the curve or not in the subgroup") from e

def scal(b: bytes) -> "ak.Scalar":
    if not isinstance(b, (bytes, bytearray)) or len(b) != SC:
        raise ZkError("bad scalar encoding")
    s = ak.Scalar.from_le_bytes_mod_order(bytes(b))
    if s.to_le_bytes() != bytes(b):
        raise ZkError("scalar not reduced")
    return s

def commit(v: int, r=None):

    if not isinstance(v, int) or not 0 <= v < 2 ** 63:
        raise ZkError("value out of range")
    r = rand_scalar() if r is None else r
    return ak.G1Point.multiexp_unchecked([G, H], [sc(v), r]), r

def bit_prove(ctx: bytes, C, b: int, r) -> bytes:
    Y = [C, C - G]
    k = rand_scalar()
    o = 1 - b
    c_sim, s_sim = rand_scalar(), rand_scalar()
    R = [None, None]
    R[b] = H * k
    R[o] = ak.G1Point.multiexp_unchecked([H, Y[o]], [s_sim, ZERO - c_sim])
    c = hs(b"ecash2-bit", ctx, pt_bytes(C), pt_bytes(R[0]), pt_bytes(R[1]))
    cs, ss = [None, None], [None, None]
    cs[o], ss[o] = c_sim, s_sim
    cs[b] = c - c_sim
    ss[b] = k + cs[b] * r
    return b"".join(x.to_le_bytes() for x in (cs[0], cs[1], ss[0], ss[1]))

def bit_verify(ctx: bytes, C, proof: bytes) -> bool:
    if len(proof) != 4 * SC:
        return False
    c0, c1, s0, s1 = (scal(proof[i * SC:(i + 1) * SC]) for i in range(4))
    R0 = ak.G1Point.multiexp_unchecked([H, C], [s0, ZERO - c0])
    R1 = ak.G1Point.multiexp_unchecked([H, C - G], [s1, ZERO - c1])
    return c0 + c1 == hs(b"ecash2-bit", ctx, pt_bytes(C), pt_bytes(R0), pt_bytes(R1))

def range_prove(ctx: bytes, v: int, r, bits: int = 63) -> bytes:

    if not 1 <= bits <= 63 or not 0 <= v < 2 ** bits:
        raise ZkError("value does not fit the range")
    rs = [rand_scalar() for _ in range(bits - 1)]
    acc = ZERO
    for i, ri in enumerate(rs, start=1):
        acc = acc + sc(2 ** i) * ri
    r0 = r - acc
    rs = [r0] + rs
    C = ak.G1Point.multiexp_unchecked([G, H], [sc(v), r])
    out = [bits.to_bytes(1, "big")]
    sub = ctx + pt_bytes(C)
    for i in range(bits):
        bi = (v >> i) & 1
        Ci = ak.G1Point.multiexp_unchecked([G, H], [sc(bi), rs[i]])
        out.append(pt_bytes(Ci))
        out.append(bit_prove(sub + i.to_bytes(1, "big"), Ci, bi, rs[i]))
    return b"".join(out)

def range_size(bits: int) -> int:
    return 1 + bits * (PT + 4 * SC)

def range_verify(ctx: bytes, C, proof: bytes, bits: int, only=None) -> bool:

    try:
        if len(proof) != range_size(bits) or proof[0] != bits:
            return False
        sub = ctx + pt_bytes(C)
        Cis, step, off = [], PT + 4 * SC, 1
        for i in range(bits):
            Ci = pt(proof[off:off + PT])
            if (only is None or i in only) and not bit_verify(sub + i.to_bytes(1, "big"), Ci, proof[off + PT:off + step]):
                return False
            Cis.append(Ci)
            off += step
        total = ak.G1Point.multiexp_unchecked(Cis, [sc(2 ** i) for i in range(bits)])
        return total == C
    except ZkError:
        return False

def excess(ins: list, outs: list, fee: int):

    E = G * ZERO
    for C in ins:
        E = E + C
    for C in outs:
        E = E - C
    return E - G * sc(fee)

def balance_prove(ctx: bytes, ins: list, outs: list, fee: int, r_in: list, r_out: list) -> bytes:
    rho = ZERO
    for r in r_in:
        rho = rho + r
    for r in r_out:
        rho = rho - r
    E = excess(ins, outs, fee)
    k = rand_scalar()
    R = H * k
    c = hs(b"ecash2-balance", ctx, pt_bytes(E), pt_bytes(R))
    s = k + c * rho
    return pt_bytes(R) + s.to_le_bytes()

def pts_fast(bs: list):

    if not (bls.blst_on() and LEVER_A) or not bs:
        return None
    if any(not isinstance(b, (bytes, bytearray)) or len(b) != PT or ONE_IDENTITY and b[0] & 0x40 and bytes(b) != IDENTITY
           for b in bs):
        return None
    out = ctypes.create_string_buffer(96 * len(bs))
    if not bls._ret(bls.lib().bf_decode(len(bs), b"".join(bytes(b) for b in bs), out)):
        return None
    r = out.raw
    return [ak.G1Point.from_xy_bytes_unchecked_be(r[96 * i:96 * i + 96]) for i in range(len(bs))]

def _balance_fast(ctx: bytes, ins: list, outs: list, fee: int, proof: bytes) -> bool:

    if not 0 <= fee < 2 ** 255:
        raise ZkError("scalar out of range")
    xy = b"".join(P.to_xy_bytes_be() for P in list(ins) + list(outs))
    coef = ((-fee) % bls.R).to_bytes(32, "little")
    return bls._ret(bls.lib().bf_balance(bytes(ctx), len(ctx), len(ins), len(outs), xy, coef, bytes(proof), len(proof)))

def balance_verify(ctx: bytes, ins: list, outs: list, fee: int, proof: bytes) -> bool:
    if bls.blst_on() and LEVER_A and type(fee) is int and isinstance(proof, (bytes, bytearray)) and \
            isinstance(ctx, (bytes, bytearray)):
        try:
            return _balance_fast(ctx, ins, outs, fee, proof)
        except ZkError:
            return False
    try:
        if len(proof) != PT + SC:
            return False
        R, s = pt(proof[:PT]), scal(proof[PT:])
        E = excess(ins, outs, fee)
        c = hs(b"ecash2-balance", ctx, pt_bytes(E), pt_bytes(R))
        return H * s == R + E * c
    except ZkError:
        return False
