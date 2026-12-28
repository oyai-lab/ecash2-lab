import hashlib

from . import zk

ak = zk.ak
Q = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

def _int(s) -> int:
    return int.from_bytes(s.to_le_bytes(), "little")

def _sc(x: int):
    return zk.sc(x % Q)

def _masks(ctx: bytes, K, j: int):
    kb, jb = zk.pt_bytes(K), j.to_bytes(2, "big")
    return zk.hs(b"ecash2-tollagg-f", ctx, kb, jb), zk.hs(b"ecash2-tollagg-s", ctx, kb, jb)

def keygen():
    x = zk.rand_scalar()
    return x, zk.G * x

def deal(ctx: bytes, fee: int, fee_r, members: list, t: int) -> dict:

    n = len(members)
    if not 1 <= t <= n:
        raise zk.ZkError("threshold out of range")
    a = [zk.sc(fee)] + [zk.rand_scalar() for _ in range(t - 1)]
    b = [fee_r] + [zk.rand_scalar() for _ in range(t - 1)]
    C = [ak.G1Point.multiexp_unchecked([zk.G, zk.H], [a[k], b[k]]) for k in range(1, t)]
    e = zk.rand_scalar()
    E = zk.G * e
    shares = []
    for j, X in enumerate(members, start=1):
        js = zk.sc(j)
        f, s, p = zk.ZERO, zk.ZERO, zk.ONE
        for k in range(t):
            f, s, p = f + a[k] * p, s + b[k] * p, p * js
        m1, m2 = _masks(ctx, X * e, j)
        shares.append(((f + m1).to_le_bytes() + (s + m2).to_le_bytes()).hex())
    return {"C": [zk.pt_bytes(c).hex() for c in C], "E": zk.pt_bytes(E).hex(), "enc": shares}

def well_formed(d, n: int, t: int) -> bool:

    try:
        if type(d) is not dict or set(d) != {"C", "E", "enc"} or type(d["C"]) is not list or type(d["enc"]) is not list:
            return False
        if len(d["C"]) != t - 1 or len(d["enc"]) != n:
            return False
        for c in d["C"] + [d["E"]]:
            if type(c) is not str:
                return False
            zk.pt(bytes.fromhex(c))
        for s in d["enc"]:
            if type(s) is not str or len(s) != 128:
                return False
            bytes.fromhex(s)
        return True
    except (ValueError, zk.ZkError):
        return False

def _expected(fee_c, C: list, j: int):

    js = zk.sc(j)
    pts, scs, p = [fee_c], [zk.ONE], zk.ONE
    for c in C:
        p = p * js
        pts.append(c)
        scs.append(p)
    return ak.G1Point.multiexp_unchecked(pts, scs)

def _decrypt(ctx: bytes, d: dict, j: int, K):
    raw = bytes.fromhex(d["enc"][j - 1])
    m1, m2 = _masks(ctx, K, j)
    f = ak.Scalar.from_le_bytes_mod_order(raw[:32]) - m1
    s = ak.Scalar.from_le_bytes_mod_order(raw[32:]) - m2
    return f, s

def _share_ok(fee_c, d: dict, j: int, f, s) -> bool:
    C = [zk.pt(bytes.fromhex(c)) for c in d["C"]]
    got = ak.G1Point.multiexp_unchecked([zk.G, zk.H], [f, s])
    return zk.pt_bytes(got) == zk.pt_bytes(_expected(fee_c, C, j))

def open_share(ctx: bytes, d: dict, fee_c, j: int, x):

    E = zk.pt(bytes.fromhex(d["E"]))
    f, s = _decrypt(ctx, d, j, E * x)
    return (f, s) if _share_ok(fee_c, d, j, f, s) else None

def take_share(ctx: bytes, d: dict, j: int, x):

    E = zk.pt(bytes.fromhex(d["E"]))
    return _decrypt(ctx, d, j, E * x)

def complain(ctx: bytes, d: dict, j: int, x) -> dict:

    E = zk.pt(bytes.fromhex(d["E"]))
    X, K = zk.G * x, E * x
    k = zk.rand_scalar()
    A, B = zk.G * k, E * k
    c = zk.hs(b"ecash2-tollagg-dleq", ctx, *(zk.pt_bytes(P) for P in (X, E, K, A, B)))
    return {"j": j, "K": zk.pt_bytes(K).hex(), "c": c.to_le_bytes().hex(), "z": (k + c * x).to_le_bytes().hex()}

def complaint_holds(ctx: bytes, d: dict, fee_c, X, comp: dict) -> bool:

    try:
        j = comp["j"]
        if type(j) is not int or not 1 <= j <= len(d["enc"]):
            return False
        E, K = zk.pt(bytes.fromhex(d["E"])), zk.pt(bytes.fromhex(comp["K"]))
        c, z = zk.scal(bytes.fromhex(comp["c"])), zk.scal(bytes.fromhex(comp["z"]))
        A = ak.G1Point.multiexp_unchecked([zk.G, X], [z, zk.ZERO - c])
        B = ak.G1Point.multiexp_unchecked([E, K], [z, zk.ZERO - c])
        if zk.hs(b"ecash2-tollagg-dleq", ctx, *(zk.pt_bytes(P) for P in (X, E, K, A, B))).to_le_bytes() != c.to_le_bytes():
            return False
        f, s = _decrypt(ctx, d, j, K)
        return not _share_ok(fee_c, d, j, f, s)
    except (KeyError, TypeError, ValueError, zk.ZkError):
        return False

def member_sum(shares: list):

    F, S = zk.ZERO, zk.ZERO
    for f, s in shares:
        F, S = F + f, S + s
    return F, S

def _summed(deals: list):

    tot = [ak.G1Point.identity()]
    for fee_c, d in deals:
        C = [fee_c] + [zk.pt(bytes.fromhex(c)) for c in d["C"]]
        while len(tot) < len(C):
            tot.append(ak.G1Point.identity())
        for k, c in enumerate(C):
            tot[k] = tot[k] + c
    return tot

def sum_ok(deals: list, j: int, F, S) -> bool:

    tot = _summed(deals)
    got = ak.G1Point.multiexp_unchecked([zk.G, zk.H], [F, S])
    return zk.pt_bytes(got) == zk.pt_bytes(_expected(tot[0], tot[1:], j))

def sums_ok(deals: list, sums: dict) -> dict:

    if not sums:
        return {}
    tot = _summed(deals)
    js = sorted(sums)
    r = {j: zk.rand_scalar() for j in js}
    F = S = zk.ZERO
    w = [zk.ZERO] * len(tot)
    for j in js:
        F, S = F + r[j] * sums[j][0], S + r[j] * sums[j][1]
        p = zk.ONE
        jj = zk.sc(j)
        for k in range(len(tot)):
            w[k] = w[k] + r[j] * p
            p = p * jj
    lhs = ak.G1Point.multiexp_unchecked([zk.G, zk.H], [F, S])
    rhs = ak.G1Point.multiexp_unchecked(list(tot), w)
    if zk.pt_bytes(lhs) == zk.pt_bytes(rhs):
        return dict(sums)
    out = {}
    for j in js:
        got = ak.G1Point.multiexp_unchecked([zk.G, zk.H], [sums[j][0], sums[j][1]])
        if zk.pt_bytes(got) == zk.pt_bytes(_expected(tot[0], tot[1:], j)):
            out[j] = sums[j]
    return out

def total(deals: list, sums: dict, t: int):

    js = sorted(sums)[:t]
    if len(js) < t:
        return None
    T, R = zk.ZERO, zk.ZERO
    for j in js:
        num, den = 1, 1
        for m in js:
            if m != j:
                num, den = num * m % Q, den * (m - j) % Q
        lam = _sc(num * pow(den, -1, Q))
        T, R = T + sums[j][0] * lam, R + sums[j][1] * lam
    want = _summed(deals)[0]
    got = ak.G1Point.multiexp_unchecked([zk.G, zk.H], [T, R])
    if zk.pt_bytes(got) != zk.pt_bytes(want):
        return None
    v = _int(T)
    return v if v < 2 ** 64 else None

def deal_bytes(d: dict) -> int:
    return len(d["C"]) * zk.PT + zk.PT + len(d["enc"]) * 2 * zk.SC

def ctx_of(account: str, index: int, fee_c_hex: str) -> bytes:
    return hashlib.sha256(b"ecash2-tollagg-ctx" + account.encode() + index.to_bytes(8, "big") +
                          bytes.fromhex(fee_c_hex)).digest()
