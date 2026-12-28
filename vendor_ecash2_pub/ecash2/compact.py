import ctypes
import os
import threading

import py_arkworks_bls12381 as ak

from . import bls, zk
from .zk import G, H, PT, SC, ONE, ZERO, ZkError, pt, pt_bytes, rand_scalar, scal, sc

MAXN = 1024
U = ak.G1Point.hash_to_curve(msg=b"U", dst=b"ecash2-compact-v1")
_g: list = []
_h: list = []
msm = ak.G1Point.multiexp_unchecked

def _bases(n):
    for i in range(len(_g), n):
        _g.append(ak.G1Point.hash_to_curve(msg=b"g" + i.to_bytes(4, "big"), dst=b"ecash2-compact-v1"))
        _h.append(ak.G1Point.hash_to_curve(msg=b"h" + i.to_bytes(4, "big"), dst=b"ecash2-compact-v1"))
    return _g[:n], _h[:n]

def _size(widths) -> int:
    if not widths or any(type(b) is not int or not 1 <= b <= 63 for b in widths) or sum(widths) > MAXN:
        raise ZkError("bad widths")
    n = 1
    while n < sum(widths):
        n *= 2
    return n

def proof_size(widths) -> int:
    return (4 + 2 * (_size(widths).bit_length() - 1)) * PT + 5 * SC

class _Transcript:

    def __init__(self, ctx, widths, Vs):
        self.s = zk.hs(b"ecash2-compact", ctx, bytes(widths), *[pt_bytes(V) for V in Vs]).to_le_bytes()

    def challenge(self, tag, *msgs):
        c = zk.hs(b"ecash2-compact-" + tag, self.s, *msgs)
        if c.is_zero():
            raise ZkError("zero challenge")
        self.s = c.to_le_bytes()
        return c

def _powers(x, n):
    out, a = [], ONE
    for _ in range(n):
        out.append(a)
        a = a * x
    return out

def _ip(a, b):
    t = ZERO
    for x, y in zip(a, b):
        t = t + x * y
    return t

def _weights(widths, n, z):

    e, zj = [], z * z
    for b in widths:
        t = zj
        for _ in range(b):
            e.append(t)
            t = t + t
        zj = zj * z
    return e + [ZERO] * (n - len(e))

def prove(ctx: bytes, values: list, blinds: list, widths: list) -> bytes:
    n = _size(widths)
    if not len(values) == len(blinds) == len(widths) or any(
            type(v) is not int or not 0 <= v < 2 ** b for v, b in zip(values, widths)):
        raise ZkError("value does not fit the range")
    if bls.blst_on():
        return _fast_prove(ctx, values, blinds, widths, n)
    g, h = _bases(n)
    Vs = [msm([G, H], [sc(v), r]) for v, r in zip(values, blinds)]
    tr = _Transcript(ctx, widths, Vs)
    bits = [(v >> k) & 1 for v, b in zip(values, widths) for k in range(b)]
    bits += [0] * (n - len(bits))
    aL = [ONE if b else ZERO for b in bits]
    aR = [x - ONE for x in aL]
    sL, sR = [rand_scalar() for _ in range(n)], [rand_scalar() for _ in range(n)]
    alpha, rho, t1r, t2r = (rand_scalar() for _ in range(4))
    A, S = msm([H] + g + h, [alpha] + aL + aR), msm([H] + g + h, [rho] + sL + sR)
    out = [pt_bytes(A), pt_bytes(S)]
    y = tr.challenge(b"y", *out)
    z = tr.challenge(b"z")
    yn, e = _powers(y, n), _weights(widths, n, z)
    l0 = [x - z for x in aL]
    r0 = [yi * (x + z) + ei for yi, x, ei in zip(yn, aR, e)]
    r1 = [yi * x for yi, x in zip(yn, sR)]
    t1, t2 = _ip(l0, r1) + _ip(sL, r0), _ip(sL, r1)
    T = [pt_bytes(msm([G, H], [t1, t1r])), pt_bytes(msm([G, H], [t2, t2r]))]
    x = tr.challenge(b"x", *T)
    lv = [a + b * x for a, b in zip(l0, sL)]
    rv = [a + b * x for a, b in zip(r0, r1)]
    taux, zj = t1r * x + t2r * x * x, z * z
    for r in blinds:
        taux = taux + zj * r
        zj = zj * z
    three = [k.to_le_bytes() for k in (taux, alpha + rho * x, _ip(lv, rv))]
    Q = U * tr.challenge(b"w", *three)
    yi = _powers(y.inverse(), n)

    gw = [[(i, ONE)] for i in range(n)]
    hw = [[(i, yi[i])] for i in range(n)]
    LR = []

    def side(gws, a_s, hws, b_s, cross):
        ps, ks = [Q], [cross]
        for ws, a in zip(gws, a_s):
            for i, w in ws:
                ps.append(g[i])
                ks.append(w * a)
        for ws, b in zip(hws, b_s):
            for i, w in ws:
                ps.append(h[i])
                ks.append(w * b)
        return pt_bytes(msm(ps, ks))

    while len(lv) > 1:
        k = len(lv) // 2
        L = side(gw[k:], lv[:k], hw[:k], rv[k:], _ip(lv[:k], rv[k:]))
        R = side(gw[:k], lv[k:], hw[k:], rv[:k], _ip(lv[k:], rv[:k]))
        LR += [L, R]
        c = tr.challenge(b"u", L, R)
        ci = c.inverse()
        lv = [a * c + b * ci for a, b in zip(lv[:k], lv[k:])]
        rv = [a * ci + b * c for a, b in zip(rv[:k], rv[k:])]
        gw = [[(i, w * ci) for i, w in x] + [(i, w * c) for i, w in y_] for x, y_ in zip(gw[:k], gw[k:])]
        hw = [[(i, w * c) for i, w in x] + [(i, w * ci) for i, w in y_] for x, y_ in zip(hw[:k], hw[k:])]
    return b"".join(out + T + three + [lv[0].to_le_bytes(), rv[0].to_le_bytes()] + LR)

def _fast_prove(ctx, values, blinds, widths, n) -> bytes:

    if not isinstance(ctx, bytes):
        raise ZkError("bad context")
    draws = b"".join(rand_scalar().to_le_bytes() for _ in range(2 * n + 4))
    bl = b"".join(r.to_le_bytes() for r in blinds)
    out = ctypes.create_string_buffer(proof_size(widths))
    r = bls.lib().bf_range_prove(ctx, len(ctx), len(widths), bytes(widths), (ctypes.c_uint64 * len(values))(*values),
                                 bl, len(draws), draws, out, len(out))
    if r < 0:
        raise RuntimeError("blsfast failed")
    if r == 0:
        raise ZkError("no proof")
    return out.raw

def _equation(ctx, Vs, widths, proof, acc):

    n = _size(widths)
    if len(Vs) != len(widths) or not isinstance(proof, bytes) or len(proof) != proof_size(widths):
        raise ZkError("a proof of the wrong shape")
    g, h = _bases(n)
    p = [proof[i * PT:(i + 1) * PT] for i in range(4)]
    s5 = [proof[4 * PT + i * SC:4 * PT + (i + 1) * SC] for i in range(5)]
    taux, mu, t, a, b = (scal(x) for x in s5)
    off = 4 * PT + 5 * SC
    lr = [proof[i:i + PT] for i in range(off, len(proof), PT)]
    A, S, T1, T2 = (pt(x) for x in p)
    LR = [pt(x) for x in lr]
    tr = _Transcript(ctx, widths, Vs)
    y = tr.challenge(b"y", p[0], p[1])
    z = tr.challenge(b"z")
    x = tr.challenge(b"x", p[2], p[3])
    w = tr.challenge(b"w", *s5[:3])
    us = [tr.challenge(b"u", lr[i], lr[i + 1]) for i in range(0, len(lr), 2)]
    uis = [u.inverse() for u in us]
    c1, c2 = (ak.Scalar.from_le_bytes(os.urandom(16) + bytes(16)) for _ in range(2))

    s = [ONE]
    for u, ui in zip(us, uis):
        s = [v for q in s for v in (q * ui, q * u)]
    yinv, e = y.inverse(), _weights(widths, n, z)
    az, bz = c2 * a, c2 * b
    c2z, yk, sumy, ypos = c2 * z, ONE, ZERO, ONE
    for i in range(n):
        acc["g"][i] = acc["g"][i] - c2z - az * s[i]
        acc["h"][i] = acc["h"][i] + c2z + yk * (c2 * e[i] - bz * s[n - 1 - i])
        yk = yk * yinv
        sumy = sumy + ypos
        ypos = ypos * y
    delta, zj, vs = (z - z * z) * sumy, z * z, []
    for bits in widths:
        vs.append(zj)
        zj = zj * z
        delta = delta - zj * sc(2 ** bits - 1)
    acc["G"] = acc["G"] + c1 * (delta - t)
    acc["H"] = acc["H"] - c1 * taux - c2 * mu
    acc["U"] = acc["U"] + c2 * w * (t - a * b)
    pts = list(Vs) + [T1, T2, A, S] + LR
    ks = [c1 * v for v in vs] + [c1 * x, c1 * x * x, c2, c2 * x]
    for u, ui in zip(us, uis):
        ks += [c2 * u * u, c2 * ui * ui]
    return pts, ks

def _fast_batch(items) -> bool:
    lens, data = [], []
    for ctx, Vs, widths, proof in items:
        _size(widths)
        if len(Vs) != len(widths) or not isinstance(proof, bytes) or not isinstance(ctx, bytes):
            raise ZkError("a proof of the wrong shape")
        lens += [len(ctx), len(widths), len(proof)]
        data += [ctx, bytes(widths)] + [V.to_xy_bytes_be() for V in Vs] + [proof]
    d = b"".join(data)
    r = bls.lib().bf_range(len(items), (ctypes.c_uint64 * len(lens))(*lens), d, len(d), os.urandom(32 * len(items)))
    if r < 0:
        raise RuntimeError("blsfast failed")
    return r == 1

def verify_batch(items: list) -> bool:

    try:
        if not items:
            return True
        if bls.blst_on():
            return _fast_batch(items)
        n = max(_size(w) for _, _, w, _ in items)
        g, h = _bases(n)
        acc = {"g": [ZERO] * n, "h": [ZERO] * n, "G": ZERO, "H": ZERO, "U": ZERO}
        pts, ks = [], []
        for ctx, Vs, widths, proof in items:
            P, k = _equation(ctx, Vs, widths, proof, acc)
            pts += P
            ks += k
        return msm(pts + g + h + [G, H, U], ks + acc["g"] + acc["h"] + [acc["G"], acc["H"], acc["U"]]) \
            == ak.G1Point.identity()
    except (ZkError, TypeError, ValueError, IndexError):
        return False

def verify(ctx: bytes, Vs: list, widths: list, proof: bytes) -> bool:
    return verify_batch([(ctx, Vs, widths, proof)])

class Batcher:

    def __init__(self, most: int = 64):
        if type(most) is not int or most < 1:
            raise ValueError("compact_batch must be 1 or more")
        self.most = self.size = most
        self.cv = threading.Condition()
        self.queue: list = []
        self.busy = False
        self.batches = self.checked = self.largest = 0

    def verify(self, ctx: bytes, Vs: list, widths: list, proof: bytes) -> bool:
        slot = [(ctx, Vs, widths, proof), None]
        with self.cv:
            self.queue.append(slot)
        while True:
            with self.cv:
                while slot[1] is None and self.busy:
                    self.cv.wait()
                if slot[1] is not None:
                    break
                self.busy = True
                take = self.queue[:self.size]
                del self.queue[:self.size]
            answers = None
            try:
                answers = self._judge([s[0] for s in take])
            finally:
                with self.cv:
                    self.busy = False
                    for i, s in enumerate(take):
                        s[1] = "alone" if answers is None else answers[i]
                    self.batches += 1
                    self.checked += len(take)
                    self.largest = max(self.largest, len(take))
                    if answers is not None and len(take) > 1 and not all(answers):
                        self.size = max(1, self.size // 2)
                    elif answers is not None and all(answers) and len(take) == self.size:
                        self.size = min(self.most, self.size * 2)
                    self.cv.notify_all()
        return verify(ctx, Vs, widths, proof) if slot[1] == "alone" else slot[1]

    def _judge(self, items: list, known_bad: bool = False) -> list:

        if not known_bad and verify_batch(items):
            return [True] * len(items)
        if len(items) == 1:
            return [False]
        k = len(items) // 2
        left = self._judge(items[:k])
        return left + self._judge(items[k:], known_bad=all(left))
