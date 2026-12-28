import bisect
import hashlib
from dataclasses import dataclass, field
from fractions import Fraction

import numpy as np

from .exchange import BAND, CURRENCIES, ref_prices, units

HELPERS = 8
COPIES = 2

def share_curves(s, t, a, L, n=len(CURRENCIES)) -> dict:

    out = {}
    s, t, a, L = np.asarray(s, int), np.asarray(t, int), np.asarray(a, np.int64), np.asarray(L, float)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            m = (s == i) & (t == j)
            if not m.any():
                continue
            am, Lm = a[m], L[m]
            mk = np.isnan(Lm)
            market = int(am[mk].sum())
            lim, amt = Lm[~mk], am[~mk]
            if len(lim):
                u, inv = np.unique(lim, return_inverse=True)
                tot = np.zeros(len(u), np.int64)
                np.add.at(tot, inv, amt)
            else:
                u, tot = np.zeros(0), np.zeros(0, np.int64)
            out[(i, j)] = (market, u, tot)
    return out

def curves_digest(c: dict) -> bytes:
    h = hashlib.sha256(b"sum-clear-curves")
    for k in sorted(c):
        market, lim, amt = c[k]
        h.update(repr((k, int(market))).encode())
        h.update(np.asarray(lim, float).tobytes())
        h.update(np.asarray(amt, np.int64).tobytes())
    return h.digest()

def merge_curves(parts) -> "Curves":

    pairs = {}
    for c in parts:
        for k, v in c.items():
            pairs.setdefault(k, []).append(v)
    out = {}
    for k, vs in pairs.items():
        market = sum(int(v[0]) for v in vs)
        lim = np.concatenate([v[1] for v in vs]) if vs else np.zeros(0)
        amt = np.concatenate([v[2] for v in vs]) if vs else np.zeros(0, np.int64)
        if len(lim):
            o = np.argsort(lim, kind="stable")
            lim, amt = lim[o], amt[o]
            u, start = np.unique(lim, return_index=True)
            tot = np.add.reduceat(amt, start)
            cum = np.cumsum(tot)
        else:
            u, cum = np.zeros(0), np.zeros(0, np.int64)
        out[k] = (market, u.tolist(), cum.tolist())
    return Curves(out)

@dataclass
class Curves:

    pairs: dict

    def offered(self, i, j, rate) -> int:
        v = self.pairs.get((i, j))
        if v is None:
            return 0
        market, lim, cum = v
        k = bisect.bisect_right(lim, rate)
        return market + (cum[k - 1] if k else 0)

    def excess(self, p, n):

        e = np.zeros(n)
        for (i, j) in self.pairs:
            v = self.offered(i, j, p[i] / p[j]) * p[i]
            e[j] += v
            e[i] -= v
        return e

    def steps(self) -> int:
        return sum(len(v[1]) for v in self.pairs.values())

    def excess_k(self, p, k) -> float:

        e = 0.0
        for (i, j) in self.pairs:
            if j == k:
                e += self.offered(i, j, p[i] / p[j]) * p[i]
            elif i == k:
                e -= self.offered(i, j, p[i] / p[j]) * p[i]
        return e

def clear_curves(cv: Curves, n=len(CURRENCIES), ref=None, band=BAND, rounds=8):

    p = ref_prices() if ref is None else np.array(ref, float)
    p0 = p.copy()
    r0 = np.log(p0)
    for _ in range(rounds):
        for k in range(1, n):
            p[k] = p0[k]
            e0 = cv.excess_k(p, k)
            if e0 == 0:
                continue
            up = e0 > 0
            near, far = r0[k], r0[k] + (np.log1p(band) if up else np.log1p(-band))
            for _ in range(40):
                m = (near + far) / 2
                p[k] = np.exp(m)
                e = cv.excess_k(p, k)
                if (e > 0) if up else (e < 0):
                    near = m
                else:
                    far = m
            p[k] = np.exp((near + far) / 2)
    return p, cv.excess(p, n)

def executes(p, s, t, L):

    s, t, L = np.asarray(s, int), np.asarray(t, int), np.asarray(L, float)
    rate = p[s] / p[t]
    ex = np.isnan(L) | (rate >= L)
    q = units(p)
    with np.errstate(invalid="ignore"):
        close_call = np.abs(p[s] / p[t] - L) <= 1e-9 * L
    for i in np.flatnonzero(close_call):
        ex[i] = Fraction(float(L[i])) * q[t[i]] <= q[s[i]]
    return ex

@dataclass
class SumReport:
    helpers: int
    copies: int
    shares: int
    steps: int
    redone: list = field(default_factory=list)
    wrong: list = field(default_factory=list)

def helper_sums(s, t, a, L, n=len(CURRENCIES), helpers=HELPERS, copies=COPIES, liars=None):

    s, t, a, L = np.asarray(s, int), np.asarray(t, int), np.asarray(a, np.int64), np.asarray(L, float)
    N = len(a)
    nshare = max(1, min(int(helpers), N)) if N else 1
    copies = max(1, min(int(copies), nshare))
    idx = np.arange(N)
    rep = SumReport(helpers=int(helpers), copies=copies, shares=nshare, steps=0)
    parts = []
    for sh in range(nshare):
        m = idx % nshare == sh
        true = None
        got = []
        for c in range(copies):
            h = (sh + c) % nshare
            cv = share_curves(s[m], t[m], a[m], L[m], n)
            if liars and h in liars:
                cv = liars[h](cv)
            got.append((h, cv, curves_digest(cv)))
        if len({g[2] for g in got}) == 1:
            parts.append(got[0][1])
            continue
        true = share_curves(s[m], t[m], a[m], L[m], n)
        td = curves_digest(true)
        rep.redone.append(sh)
        rep.wrong.extend(h for h, _, d in got if d != td and h not in rep.wrong)
        parts.append(true)
    cv = merge_curves(parts)
    rep.steps = cv.steps()
    return cv, rep

def clear_sum(s, t, a, L, n=len(CURRENCIES), ref=None, band=BAND, rounds=8, helpers=HELPERS, copies=COPIES,
              liars=None, report=None):

    cv, rep = helper_sums(s, t, a, L, n, helpers, copies, liars)
    p, e = clear_curves(cv, n, ref, band, rounds)
    ex = executes(p, s, t, L)
    if report is not None:
        report.append(rep)
    return p, e, ex
