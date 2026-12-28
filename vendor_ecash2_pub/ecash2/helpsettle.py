from dataclasses import dataclass, field

import numpy as np

from .exchange import CURRENCIES, units
from .sumclear import COPIES, HELPERS, executes

@dataclass
class HelpReport:
    helpers: int
    copies: int
    shares: int
    redone: list = field(default_factory=list)
    wrong: list = field(default_factory=list)

def share_settle(b, s, t, a, L, p, n=len(CURRENCIES)):

    q = units(p)
    ex = executes(p, s, t, L)
    sold = [int(x) if e else 0 for x, e in zip(a.tolist(), ex.tolist())]
    bought = [x * q[i] // q[j] for x, i, j in zip(sold, s.tolist(), t.tolist())]
    nets = {}
    for w, i, j, x, y in zip(b.tolist(), s.tolist(), t.tolist(), sold, bought):
        v = nets.setdefault(str(w), [0] * n)
        v[i] -= x
        v[j] += y
    return sold, bought, nets

def check_share(res, b, s, t, a, L, p, n=len(CURRENCIES)) -> bool:

    try:
        sold, bought, nets = res
        if len(sold) != len(a) or len(bought) != len(a):
            return False
        q = units(p)
        ex = executes(p, s, t, L).tolist()
        mine = {}
        for k, (w, i, j, x, y) in enumerate(zip(b.tolist(), s.tolist(), t.tolist(), sold, bought)):
            if type(x) is not int or type(y) is not int:
                return False
            if x != (int(a[k]) if ex[k] else 0) or y != x * q[i] // q[j]:
                return False
            v = mine.setdefault(str(w), [0] * n)
            v[i] -= x
            v[j] += y
        return {w: list(v) for w, v in nets.items()} == mine
    except Exception:
        return False

def settle_helped(b, s, t, a, L, p, n=len(CURRENCIES), helpers=HELPERS, copies=COPIES, liars=None):

    b = np.asarray(b)
    s, t, a, L = np.asarray(s, int), np.asarray(t, int), np.asarray(a, np.int64), np.asarray(L, float)
    N = len(a)
    nshare = max(1, min(int(helpers), N)) if N else 1
    copies = max(1, min(int(copies), nshare))
    rep = HelpReport(helpers=int(helpers), copies=copies, shares=nshare)
    idx = np.arange(N)
    sold_all, bought_all = [0] * N, [0] * N
    nets = {}
    for sh in range(nshare):
        m = idx % nshare == sh
        args = (b[m], s[m], t[m], a[m], L[m], p)
        took = None
        for c in range(copies):
            h = (sh + c) % nshare
            res = share_settle(*args, n=n)
            if liars and h in liars:
                res = liars[h](res)
            if check_share(res, *args, n=n):
                took = took or res
            elif h not in rep.wrong:
                rep.wrong.append(h)
        if took is None:
            rep.redone.append(sh)
            took = share_settle(*args, n=n)
        so, bo, ne = took
        for k, x, y in zip(np.flatnonzero(m).tolist(), so, bo):
            sold_all[k], bought_all[k] = x, y
        for w, v in ne.items():
            acc = nets.setdefault(w, [0] * n)
            for c in range(n):
                acc[c] += v[c]
    counter = [0] * n
    for v in nets.values():
        for c in range(n):
            counter[c] -= v[c]
    if any(sum(v[c] for v in nets.values()) + counter[c] for c in range(n)):
        raise AssertionError("a currency does not net to zero")
    ex = np.array([x > 0 for x in sold_all], bool) if N else np.zeros(0, bool)
    return nets, counter, bought_all, ex, rep
