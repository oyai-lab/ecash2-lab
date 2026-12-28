from __future__ import annotations

import ast
import hashlib
import os

from nacl.secret import SecretBox

from . import zk

R_ORD = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

class AuctionShort(Exception):
    pass

def _rand() -> int:
    return int.from_bytes(os.urandom(64), "little") % R_ORD

def _poly(coeffs: list, x: int) -> int:
    y = 0
    for a in reversed(coeffs):
        y = (y * x + a) % R_ORD
    return y

def _lagrange0(xs: list) -> list:
    out = []
    for i in xs:
        num, den = 1, 1
        for j in xs:
            if j != i:
                num = num * (-j) % R_ORD
                den = den * (i - j) % R_ORD
        out.append(num * pow(den, -1, R_ORD) % R_ORD)
    return out

def _k(shared) -> bytes:
    return hashlib.sha256(b"ecash2-auction-seal" + zk.pt_bytes(shared)).digest()

def seal(pk: bytes, opening) -> bytes:

    X = zk.pt(pk)
    r = _rand()
    R = zk.G * zk.sc(r)
    return zk.pt_bytes(R) + bytes(SecretBox(_k(X * zk.sc(r))).encrypt(repr(tuple(opening)).encode()))

def _cp_challenge(i, Y, R, D, A, B) -> int:
    return int.from_bytes(zk.hs(b"ecash2-auction-cp", bytes([i]), *(zk.pt_bytes(p) for p in (Y, R, D, A, B)))
                          .to_le_bytes(), "little")

class Node:

    def __init__(self, i: int, share: int):
        self.i, self._x = i, share
        self.Y = zk.G * zk.sc(share)

    def partial(self, box: bytes):
        R = zk.pt(bytes(box[:zk.PT]))
        D = R * zk.sc(self._x)
        w = _rand()
        A, B = zk.G * zk.sc(w), R * zk.sc(w)
        c = _cp_challenge(self.i, self.Y, R, D, A, B)
        z = (w + c * self._x) % R_ORD
        return zk.pt_bytes(D), zk.pt_bytes(A), zk.pt_bytes(B), z

def partial_ok(i: int, Y, box: bytes, part) -> bool:

    try:
        R = zk.pt(bytes(box[:zk.PT]))
        D, A, B = (zk.pt(x) for x in part[:3])
        z = part[3]
        if type(z) is not int or not 0 <= z < R_ORD:
            return False
        c = _cp_challenge(i, Y, R, D, A, B)
        return zk.G * zk.sc(z) == A + Y * zk.sc(c) and R * zk.sc(z) == B + D * zk.sc(c)
    except Exception:
        return False

class DealerFree:

    def __init__(self, n: int, t: int, bad=()):
        self.n, self.t = n, t
        poly = {i: [_rand() for _ in range(t)] for i in range(1, n + 1)}
        self.C = {i: [zk.G * zk.sc(a) for a in poly[i]] for i in poly}
        sent = {(i, j): _poly(poly[i], j) for i in poly for j in poly}
        for i in bad:
            sent[(i, 1 if i != 1 else 2)] = (sent[(i, 1 if i != 1 else 2)] + 1) % R_ORD
        self.complaints = []
        for (i, j), s in sent.items():
            if zk.G * zk.sc(s) != self._at(i, j):
                self.complaints.append((j, i))
        self.qual = sorted(set(poly) - {i for _, i in self.complaints})
        if not self.qual:
            raise ValueError("no node left to make the key")
        self.share = {j: sum(sent[(i, j)] for i in self.qual) % R_ORD for j in poly}
        self.Y = {j: self._sum(self._at(i, j) for i in self.qual) for j in poly}
        self.X = self._sum(self.C[i][0] for i in self.qual)

    def _at(self, i, j):

        return self._sum(c * zk.sc(pow(j, k, R_ORD)) for k, c in enumerate(self.C[i]))

    @staticmethod
    def _sum(pts):
        out = None
        for p in pts:
            out = p if out is None else out + p
        return out

class ThresholdAuctionKey:

    def __init__(self, n: int = 7, t: int = 5, dkg: bool = False, bad_dealers=()):
        if not 1 <= t <= n <= 255:
            raise ValueError("need 1 <= t <= n <= 255")
        self.t, self.n = t, n
        self.dkg = None
        if dkg:
            self.dkg = DealerFree(n, t, bad=bad_dealers)
            self.nodes = [Node(i, self.dkg.share[i]) for i in range(1, n + 1)]
            self.pk = zk.pt_bytes(self.dkg.X)
            if any(self.dkg.Y[nd.i] != nd.Y for nd in self.nodes):
                raise ValueError("a node's share does not match its public check value")
        else:
            coeffs = [_rand() for _ in range(t)]
            self.nodes = [Node(i, _poly(coeffs, i)) for i in range(1, n + 1)]
            self.pk = zk.pt_bytes(zk.G * zk.sc(coeffs[0]))
        self.Y = {nd.i: nd.Y for nd in self.nodes}
        self.silent = set()
        self.lying = set()
        self.bad_partials = []

    def _ask(self, nd, box):
        if nd.i in self.silent:
            return None
        part = nd.partial(box)
        if nd.i in self.lying:
            part = (zk.pt_bytes(zk.pt(part[0]) + zk.G), *part[1:])
        return part

    def unseal(self, box) -> tuple:

        box = bytes(box)
        try:
            zk.pt(box[:zk.PT])
        except Exception as e:
            raise ValueError("sealed opening does not decrypt: no point") from e
        good = {}
        for nd in self.nodes:
            if len(good) == self.t:
                break
            part = self._ask(nd, box)
            if part is None:
                continue
            if partial_ok(nd.i, self.Y[nd.i], box, part):
                good[nd.i] = zk.pt(part[0])
            else:
                self.bad_partials.append((nd.i, box[:8].hex()))
        if len(good) < self.t:
            raise AuctionShort(f"{len(good)} good partials; {self.t} needed")
        xs = sorted(good)
        shared = None
        for i, lam in zip(xs, _lagrange0(xs)):
            term = good[i] * zk.sc(lam)
            shared = term if shared is None else shared + term
        try:
            o = ast.literal_eval(SecretBox(_k(shared)).decrypt(box[zk.PT:]).decode())
        except Exception as e:
            raise ValueError("sealed opening does not decrypt") from e
        if not isinstance(o, tuple):
            raise ValueError("sealed opening does not decrypt to an opening")
        return o
