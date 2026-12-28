import hashlib
import math
import os
import threading
from dataclasses import dataclass, field
from fractions import Fraction

import numpy as np

CURRENCIES = ("USD", "EUR", "BTC")
MINOR = (10**6, 10**6, 10**8)

REF_MAJOR = (1.0, 1.08, 90_000.0)
BAND = 0.02

MAX_ORDER_USD = 10**9

SCALE = 10**18

def ref_prices(ref_major=REF_MAJOR):
    return np.array(ref_major, float) / np.array(MINOR, float)

def units(p):

    q = [round(float(x) * SCALE) for x in p]
    if any(x <= 0 for x in q):
        raise ValueError("a price of zero or less")
    return q

def order_why(bid, n, q) -> str | None:

    if not (isinstance(bid, (tuple, list)) and len(bid) == 5):
        return "not an order"
    bidder, sell, buy, amount, limit = bid
    if not (type(bidder) is str and 0 < len(bidder) <= 256):
        return "bad bidder name"
    if not (type(sell) is int and type(buy) is int and 0 <= sell < n and 0 <= buy < n and sell != buy):
        return "bad currency pair"
    if not (type(amount) is int and amount > 0):
        return "the amount is not a positive whole number"
    if amount * q[sell] > MAX_ORDER_USD * SCALE:
        return "over the largest order"
    if limit is not None and not (type(limit) in (int, float) and math.isfinite(limit) and 0 < limit < 1e30):
        return "bad limit"
    return None

class Funds:

    def __init__(self, balances: dict, penalty: float = 0.01, net_release: bool = False, min_fine: int = 0):
        self.bal = {k: list(v) for k, v in balances.items()}
        self.locks = {}
        self.burned = [0] * len(CURRENCIES)
        self.penalty = penalty

        self.net_release, self.min_fine = net_release, min_fine

    def lock(self, c, bidder, sell, amount):
        have = self.bal.get(bidder)
        if have is None or have[sell] < amount:
            raise ValueError("bad bid: not funded")
        have[sell] -= amount
        self.locks[c] = (bidder, sell, amount)

    def matches(self, c, opening) -> bool:
        x = self.locks.get(c)
        return x is not None and x == (opening[0], opening[1], opening[3])

    def unopened(self, opened: set) -> list:

        out = []
        for c, (b, sell, amt) in list(self.locks.items()):
            if c in opened:
                continue
            fine = fine_on(amt, self.penalty, self.min_fine)
            self.burned[sell] += fine
            self.bal[b][sell] += amt - fine
            del self.locks[c]
            out.append(c)
        return out

    def release(self, c):
        if self.net_release:
            raise ValueError("net_release: a lock is released by settle_lock, net of what its bid sold (model 50)")
        b, sell, amt = self.locks.pop(c)
        self.bal[b][sell] += amt

    def settle_lock(self, c, sold: int, buy: int, bought: int):

        b, sell, amt = self.locks[c]
        if type(sold) is not int or type(bought) is not int or not 0 <= sold <= amt or bought < 0:
            raise ValueError("settle_lock: sold must lie within the lock and bought be at least 0")
        del self.locks[c]
        self.bal[b][sell] += amt - sold
        self.bal[b][buy] += bought

_ROUND_LOCK = threading.RLock()

def settle_round(funds, items) -> None:

    import copy
    items = list(items)
    seen = set()
    for c, sold, buy, bought in items:
        if c in seen:
            raise ValueError("settle_round: a lock named twice in one round")
        seen.add(c)
        x = funds.locks.get(c)
        if x is None:
            raise ValueError("settle_round: no lock for a bid of the round")
        amt = funds._open[c][0] if hasattr(funds, "_open") else x[2]
        if type(sold) is not int or type(bought) is not int or not 0 <= sold <= amt or bought < 0:
            raise ValueError("settle_round: sold must lie within the lock and bought be at least 0")
        if not 0 <= buy < len(funds.bal[x[0]]):
            raise ValueError("settle_round: no such currency")
    keep = [k for k in ("bal", "locks", "ledger", "_open", "_r") if hasattr(funds, k)]
    with _ROUND_LOCK:
        snap = {k: copy.copy(getattr(funds, k)) for k in keep}
        inner = {k: {w: list(v) for w, v in getattr(funds, k).items()} for k in ("bal", "ledger", "_r")
                 if hasattr(funds, k)}
        try:
            for c, sold, buy, bought in items:
                funds.settle_lock(c, sold, buy, bought)
        except Exception:
            for k, v in snap.items():
                setattr(funds, k, v)
            for k, v in inner.items():
                setattr(funds, k, v)
            raise

def round_nets(items, who) -> dict:

    out = {}
    for c, sold, buy, bought in items:
        b, sell = who[c]
        v = out.setdefault(b, [0] * len(CURRENCIES))
        v[sell] -= sold
        v[buy] += bought
    return out

def fine_on(amount: int, share: float, least: int = 0) -> int:

    fine = int(amount * share)
    if least and amount > 0:
        fine = max(fine, min(least, amount))
    return fine

class AuctionKey:

    def __init__(self):
        from nacl.public import PrivateKey
        self._sk = PrivateKey.generate()
        self.pk = bytes(self._sk.public_key)

    @staticmethod
    def seal(pk: bytes, opening) -> bytes:

        if len(pk) == 48:
            from .auctionkey import seal as tseal
            return tseal(pk, opening)
        from nacl.public import PublicKey, SealedBox
        return SealedBox(PublicKey(pk)).encrypt(repr(tuple(opening)).encode())

    def unseal(self, box) -> tuple:

        import ast
        from nacl.public import SealedBox
        try:
            o = ast.literal_eval(SealedBox(self._sk).decrypt(bytes(box)).decode())
        except Exception as e:
            raise ValueError("sealed opening does not decrypt") from e
        if not isinstance(o, tuple):
            raise ValueError("sealed opening does not decrypt to an opening")
        return o

class Book:

    def __init__(self, ncur=len(CURRENCIES), posted=None, funds: "Funds | None" = None, auction_pk: bytes = None,
                 bidder_keys: dict | None = None):
        self.auction_pk = auction_pk

        self.bidder_keys = bidder_keys
        self.box_sig = {}
        self.unbound = []
        self.sealed = {}
        self.open_report = None
        self.funds = funds
        self.n = ncur
        self.q = units(ref_prices() if posted is None else posted)
        self.commits = {}
        self.closed = False
        self.opened = []
        self.order = []
        self.own = set()

    @staticmethod
    def _digest(bidder, sell, buy, amount, limit, nonce):
        return hashlib.sha256(repr((bidder, sell, buy, amount, limit, nonce)).encode()).hexdigest()

    def commit(self, bidder, sell, buy, amount, limit=None, own=False, signer=None):

        if self.closed:
            raise ValueError("book closed")
        if isinstance(limit, (int, float)):
            limit = float(limit)
        why = order_why((bidder, sell, buy, amount, limit), self.n, self.q)
        if why:
            raise ValueError("bad bid: " + why)
        bind = self.bidder_keys is not None and self.auction_pk is not None and not own
        if bind and (signer is None or bytes(signer.verify_key) != self.bidder_keys.get(bidder)):
            raise ValueError("a sealed bid needs its bidder's signing key (bound boxes)")
        nonce = os.urandom(16).hex()
        c = self._digest(bidder, sell, buy, amount, limit, nonce)
        if own:
            self.own.add(c)
        if self.funds is not None and not own:
            self.funds.lock(c, bidder, sell, amount)
        self.commits[c] = None
        opening = (bidder, sell, buy, amount, limit, nonce)
        if self.auction_pk is not None and not own:
            self.sealed[c] = AuctionKey.seal(self.auction_pk, opening)
            if bind:
                self.box_sig[c] = signer.sign(c.encode() + self.sealed[c]).signature
        return c, opening

    def _box_bidders(self, c) -> bool:

        from nacl.signing import VerifyKey
        lock = self.funds.locks.get(c) if self.funds is not None else None
        vk = self.bidder_keys.get(lock[0]) if lock is not None else None
        if vk is None or c not in self.box_sig or c not in self.sealed:
            return False
        try:
            VerifyKey(vk).verify(c.encode() + self.sealed[c], self.box_sig[c])
            return True
        except Exception:
            return False

    def open_sealed(self, key, helped=False, bad_helpers=None) -> list:

        if self.auction_pk is None or key.pk != self.auction_pk:
            raise ValueError("open_sealed needs the book's own auction key")
        from .auctionkey import AuctionShort
        got, out = {}, []
        if helped:
            return self._open_helped(key, bad_helpers)
        for c in list(self.commits):
            if self.commits[c] is not None or c in self.own:
                continue
            if self.bidder_keys is not None and not self._box_bidders(c):
                self.unbound.append(c)
                out.append((c, "box not signed by its bidder: not judged, lock returned"))
                continue
            try:
                if c not in self.sealed:
                    raise ValueError("no sealed opening sent with the bid")
                got[c] = key.unseal(self.sealed[c])
            except AuctionShort:
                raise
            except Exception as e:
                out.append((c, str(e)))
        for c, o in got.items():
            try:
                self.open(c, o)
            except Exception as e:
                out.append((c, str(e)))
        return out

    def _open_helped(self, key, bad_helpers=None) -> list:

        from .helpopen import open_helped
        if not hasattr(key, "nodes"):
            raise ValueError("helpers open the boxes only with a threshold auction key (auctionkey)")
        out, boxes = [], {}
        for c in list(self.commits):
            if self.commits[c] is not None or c in self.own:
                continue
            if self.bidder_keys is not None and not self._box_bidders(c):
                self.unbound.append(c)
                out.append((c, "box not signed by its bidder: not judged, lock returned"))
                continue
            if c not in self.sealed:
                out.append((c, "no sealed opening sent with the bid"))
                continue
            boxes[c] = self.sealed[c]
        got, self.open_report = open_helped(key, boxes, bad=bad_helpers)
        for c in boxes:
            o = got.get(c)
            if o is None:
                out.append((c, "sealed opening does not decrypt"))
                continue
            try:
                self.open(c, o)
            except Exception as e:
                out.append((c, str(e)))
        return out

    def close(self):
        self.closed = True

    def open(self, c, opening):

        if not self.closed:
            raise ValueError("book still open")
        if not (isinstance(opening, (tuple, list)) and len(opening) == 6 and type(opening[5]) is str
                and len(opening[5]) <= 64):
            raise ValueError("not an opening")
        why = order_why(opening[:5], self.n, self.q)
        if why:
            raise ValueError("bad bid: " + why)
        if c not in self.commits or self.commits[c] is not None or self._digest(*opening) != c:
            raise ValueError("opening does not match a fresh commitment")
        if self.funds is not None and c not in self.own and not self.funds.matches(c, opening):
            raise ValueError("opening does not match its funded lock")
        self.commits[c] = tuple(opening)
        self.opened.append(tuple(opening[:5]))
        self.order.append(c)

    def penalize_unopened(self) -> list:

        if self.funds is None:
            return []
        for c in self.unbound:
            if c in self.funds.locks:
                if getattr(self.funds, "net_release", False):
                    self.funds.settle_lock(c, 0, self.funds.locks[c][1], 0)
                else:
                    self.funds.release(c)
        return self.funds.unopened(set(self.order) | set(self.unbound))

    def settle_funds(self, p, ex, atomic: bool = False, nets: dict | None = None, amounts=None) -> dict:

        if self.funds is None or not getattr(self.funds, "net_release", False):
            raise ValueError("settle_funds needs Funds or HiddenFunds with net_release")
        b, s, t, a, L = self.arrays()
        if amounts is not None:
            amounts = np.asarray(amounts, np.int64)
            if len(amounts) != len(a) or any(not 0 <= int(amounts[i]) <= int(a[i])
                                             for i, c in enumerate(self.order) if c not in self.own):
                raise ValueError("settle_funds: an amount after the cut back lies outside its bid")
            a = amounts
        sold, bought = fills(s, t, a, p, ex)
        out, items, who = {}, [], {}
        for i, c in enumerate(self.order):
            if c in self.own:
                continue
            x, y = int(sold[i]), int(bought[i])
            items.append((c, x, int(t[i]), y))
            who[c] = (str(b[i]), int(s[i]))
            out[c] = (x, y)
        if not atomic:
            for c, x, j, y in items:
                self.funds.settle_lock(c, x, j, y)
            return out
        if nets is not None:
            got = round_nets(items, who)
            for w, v in got.items():
                if list(nets.get(w, [0] * len(v))) != v:
                    raise ValueError("settle_funds: the locks' nets differ from the round's nets; nothing applied")
        settle_round(self.funds, items)
        return out

    def arrays(self):
        o = self.opened
        b = np.array([x[0] for x in o])
        s = np.array([x[1] for x in o], int)
        t = np.array([x[2] for x in o], int)
        a = np.array([x[3] for x in o], np.int64)
        L = np.array([np.nan if x[4] is None else x[4] for x in o], float)
        return b, s, t, a, L

def excess(p, s, t, a, L, n):

    rate = p[s] / p[t]
    ex = np.isnan(L) | (rate >= L)
    v = a * p[s] * ex
    return np.bincount(t, v, n) - np.bincount(s, v, n), ex

def clear(s, t, a, L, n=len(CURRENCIES), ref=None, band=BAND, rounds=8):

    p = ref_prices() if ref is None else np.array(ref, float)
    p0 = p.copy()
    r0 = np.log(p0)
    for _ in range(rounds):
        for k in range(1, n):
            p[k] = p0[k]
            e0 = excess(p, s, t, a, L, n)[0][k]
            if e0 == 0:
                continue
            up = e0 > 0
            near, far = r0[k], r0[k] + (np.log1p(band) if up else np.log1p(-band))
            for _ in range(40):
                m = (near + far) / 2
                p[k] = np.exp(m)
                e = excess(p, s, t, a, L, n)[0][k]
                if (e > 0) if up else (e < 0):
                    near = m
                else:
                    far = m
            p[k] = np.exp((near + far) / 2)
    e, ex = excess(p, s, t, a, L, n)
    q = units(p)
    with np.errstate(invalid="ignore"):
        close_call = np.abs(p[s] / p[t] - L) <= 1e-9 * L
    for i in np.flatnonzero(close_call):
        ex[i] = Fraction(float(L[i])) * q[t[i]] <= q[s[i]]
    return p, e, ex

def fills(s, t, a, p, ex):

    q = np.array(units(p), object)
    sold = a.astype(object) * ex
    return sold, sold * q[s] // q[t] if len(a) else sold

def settle(b, s, t, a, p, ex, n=len(CURRENCIES)):

    sold, bought = fills(s, t, a, p, ex)
    nets, counter = {}, [0] * n
    for who, i, j, x, y in zip(b.tolist(), s.tolist(), t.tolist(), sold.tolist(), bought.tolist()):
        v = nets.setdefault(who, [0] * n)
        v[i] -= x
        v[j] += y
        counter[i] += x
        counter[j] -= y
    return nets, counter

def cut_back(b, s, t, a, L, p, ex, sweeps=64):

    q = units(p)
    n = len(q)
    N = len(a)
    x = [int(v) for v in np.asarray(a).tolist()]
    exl = [bool(e) for e in np.asarray(ex).tolist()]
    sl, tl, Ll, bl = np.asarray(s).tolist(), np.asarray(t).tolist(), np.asarray(L, float).tolist(), list(map(str, b))
    sold_by = [[k for k in range(N) if exl[k] and sl[k] == c] for c in range(n)]
    bought_by = [[k for k in range(N) if exl[k] and tl[k] == c] for c in range(n)]

    def eligible(k):
        return exl[k] and bl[k] != "counter" and Ll[k] == Ll[k]

    def margin(k):
        return (q[sl[k]] / q[tl[k]]) / Ll[k]

    order = {c: (sorted((k for k in sold_by[c] if eligible(k)), key=lambda k: (margin(k), -k)),
                 sorted((k for k in bought_by[c] if eligible(k)), key=lambda k: (margin(k), -k))) for c in range(n)}
    def left(c):
        return sum(x[k] for k in sold_by[c]) - sum(x[k] * q[sl[k]] // q[c] for k in bought_by[c])

    def value():
        return sum(abs(left(c)) * q[c] for c in range(n))

    v0 = value()
    for _ in range(sweeps):
        changed, before = False, list(x)
        for c in range(n):
            r = left(c)
            if r > 0:
                for k in order[c][0]:
                    if r <= 0:
                        break
                    d = min(x[k], r)
                    if d:
                        x[k] -= d
                        r -= d
                        changed = True
            elif r < 0:
                need = -r
                for k in order[c][1]:
                    if need <= 0:
                        break
                    i = sl[k]
                    d = min(x[k], need * q[c] // q[i])
                    if d <= 0:
                        continue
                    was = x[k] * q[i] // q[c]
                    x[k] -= d
                    need -= was - x[k] * q[i] // q[c]
                    changed = True
        if not changed:
            break
        v1 = value()
        if v1 > v0 - max(q):
            x = before
            break
        v0 = v1
    return x

class Allowance:

    def __init__(self, cap):
        self.cap = dict(cap)
        self.pos = {k: 0.0 for k in cap}
        self.lock = threading.Lock()

    def convert(self, pair, value):
        with self.lock:
            new = self.pos[pair] + value
            if abs(new) > self.cap[pair] and abs(new) >= abs(self.pos[pair]):
                return False
            self.pos[pair] = new
            return True

    def undo(self, pair, value):

        with self.lock:
            self.pos[pair] -= value

    def offset(self, pair, value):

        with self.lock:
            e = self.pos[pair]
            d = min(float(value), abs(e))
            self.pos[pair] = e - d if e > 0 else e + d
            return d

SHADOW_UNIT = 10**6
SHADOW_ALPHA = Fraction(3, 100)

class ShadowAllowance:

    def __init__(self, pairs, nodes, floor_units, alpha=SHADOW_ALPHA):
        if not nodes or len(set(nodes)) != len(nodes):
            raise ValueError("nodes must be distinct and at least one")
        if int(floor_units) != floor_units or floor_units < 0:
            raise ValueError("the floor is a whole number of shadow units")
        self.pairs, self.nodes = list(pairs), list(nodes)
        self.floor, self.alpha = int(floor_units), Fraction(alpha)
        self.lock = threading.Lock()
        self.pos = {n: {pr: 0 for pr in self.pairs} for n in self.nodes}
        self.gross = {pr: 0 for pr in self.pairs}
        self.era = 0
        self.cap, self.share = {}, {}
        self._split({pr: self.floor for pr in self.pairs})

    def _split(self, cap):
        self.cap = dict(cap)
        self.share = {n: {} for n in self.nodes}
        for pr in self.pairs:
            used = [abs(self.pos[n][pr]) for n in self.nodes]
            q, r = divmod(self.cap[pr] - sum(used), len(self.nodes))
            for i, n in enumerate(self.nodes):
                self.share[n][pr] = used[i] + q + (1 if i < r else 0)

    def convert(self, node, pair, v):

        if int(v) != v:
            raise ValueError("whole shadow units only")
        with self.lock:
            if node not in self.pos or pair not in self.cap:
                raise ValueError("unknown node or pair")
            e = self.pos[node][pair]
            new = e + int(v)
            if abs(new) > self.share[node][pair] and abs(new) >= abs(e):
                return False
            self.pos[node][pair] = new
            self.gross[pair] += abs(int(v))
            return True

    def undo(self, node, pair, v):

        with self.lock:
            self.pos[node][pair] -= int(v)
            self.gross[pair] -= abs(int(v))

    def offset(self, node, pair, units):

        if int(units) != units or units < 0:
            raise ValueError("a non-negative whole number of shadow units")
        with self.lock:
            e = self.pos[node][pair]
            d = min(int(units), abs(e))
            self.pos[node][pair] = e - d if e > 0 else e + d
            return d

    def room(self, node, pair):
        return self.share[node][pair] - abs(self.pos[node][pair])

    def transfer(self, src, dst, pair, units):

        if int(units) != units or units <= 0:
            raise ValueError("a positive whole number of shadow units")
        with self.lock:
            if src == dst or src not in self.share or dst not in self.share:
                raise ValueError("unknown or same node")
            if self.room(src, pair) < units:
                return False
            self.share[src][pair] -= units
            self.share[dst][pair] += units
            return True

    def new_era(self):

        with self.lock:
            cap = {}
            for pr in self.pairs:
                fl = getattr(self, "floor_pair", {}).get(pr, self.floor)
                a = max(fl, math.floor(self.alpha * self.gross[pr]))
                cap[pr] = max(a, sum(abs(self.pos[n][pr]) for n in self.nodes))
            self._split(cap)
            self.gross = {pr: 0 for pr in self.pairs}
            self.era += 1

    def net(self, pair):
        return sum(self.pos[n][pair] for n in self.nodes)

    def conserved(self):
        with self.lock:
            return all(sum(self.share[n][pr] for n in self.nodes) == self.cap[pr]
                       and all(abs(self.pos[n][pr]) <= self.share[n][pr] for n in self.nodes)
                       and abs(self.net(pr)) <= self.cap[pr] for pr in self.pairs)

def share_back(mags, x):

    total = sum(mags)
    if any(int(m) != m or m < 0 for m in mags) or int(x) != x or not 0 <= x <= total:
        raise ValueError("whole units, 0 <= x <= the sum of the magnitudes")
    if x == 0:
        return [0] * len(mags)
    parts = [x * m // total for m in mags]
    r = x - sum(parts)
    for k, m in enumerate(mags):
        if r == 0:
            break
        if parts[k] < m:
            parts[k] += 1
            r -= 1
    return parts

def pair_offsets(pos, budget):

    left = {c: abs(v) for c, v in budget.items()}
    sgn = {c: (1 if v > 0 else -1) for c, v in budget.items() if v}
    out = {}
    for pr, e in sorted(((pr, e) for pr, e in pos.items() if e), key=lambda t: (abs(t[1]), t[0])):
        lng, sht = (pr[0], pr[1]) if e > 0 else (pr[1], pr[0])
        if sgn.get(lng) != -1 or sgn.get(sht) != 1:
            continue
        d = min(abs(e), left[lng], left[sht])
        if d > 0:
            out[pr] = d
            left[lng] -= d
            left[sht] -= d
    return out

class CurrencyCap:

    def __init__(self, caps, holders):
        if not holders or len(set(holders)) != len(holders):
            raise ValueError("holders must be distinct and at least one")
        if any(int(c) != c or c < 0 for c in caps):
            raise ValueError("each cap is a whole number of minor units")
        self.caps, self.holders = [int(c) for c in caps], list(holders)
        self.lock = threading.Lock()
        self.pos = {h: [0] * len(self.caps) for h in self.holders}
        self.share = {h: [0] * len(self.caps) for h in self.holders}
        self.outside = [0] * len(self.caps)
        for c in range(len(self.caps)):
            self._split(c)

    def _split(self, c):

        q, r = divmod(max(0, self.caps[c] - self.outside[c]), len(self.holders))
        for i, h in enumerate(self.holders):
            self.share[h][c] = q + (1 if i < r else 0)

    def set_outside(self, c, residual):

        if int(residual) != residual:
            raise ValueError("whole minor units")
        with self.lock:
            self.outside[c] = abs(int(residual))
            self._split(c)

    def _total_ok(self, c, old, new):

        if abs(new) <= abs(old):
            return True
        tot = sum(abs(self.pos[h][c]) for h in self.holders) - abs(old) + abs(new) + self.outside[c]
        return tot <= self.caps[c]

    @staticmethod
    def _fits(old, new, share):
        return abs(new) <= share or abs(new) < abs(old)

    def convert(self, holder, sell, amount, buy, out):

        if int(amount) != amount or int(out) != out or amount < 0 or out < 0 or sell == buy:
            raise ValueError("whole non-negative minor units of two currencies")
        with self.lock:
            if holder not in self.pos:
                raise ValueError("unknown holder")
            e = self.pos[holder]
            ns, nb = e[sell] + int(amount), e[buy] - int(out)
            if not (self._fits(e[sell], ns, self.share[holder][sell]) and self._fits(e[buy], nb, self.share[holder][buy])
                    and self._total_ok(sell, e[sell], ns) and self._total_ok(buy, e[buy], nb)):
                return False
            e[sell], e[buy] = ns, nb
            return True

    def undo(self, holder, sell, amount, buy, out):
        with self.lock:
            self.pos[holder][sell] -= int(amount)
            self.pos[holder][buy] += int(out)

    def lay_off(self, c, x, parts=None):

        if int(x) != x:
            raise ValueError("whole minor units")
        x = int(x)
        with self.lock:
            sign = 1 if x < 0 else -1
            side = [h for h in self.holders if sign * self.pos[h][c] > 0]
            mags = [sign * self.pos[h][c] for h in side]
            take = min(abs(x), sum(mags))
            for h, part in zip(side, share_back(mags, take)):
                self.pos[h][c] -= sign * part
                if parts is not None and part:
                    parts[h] = -sign * part
            return -sign * take

    def net(self, c):
        return sum(self.pos[h][c] for h in self.holders)

    def within(self):
        with self.lock:
            return all(sum(self.share[h][c] for h in self.holders) == max(0, self.caps[c] - self.outside[c])
                       and sum(abs(self.pos[h][c]) for h in self.holders) + self.outside[c] <= self.caps[c]
                       for c in range(len(self.caps)))

@dataclass
class Conversion:
    instant: bool
    out: int
    bid: tuple = None

@dataclass
class Auction:
    prices: np.ndarray
    nets: dict
    counter: list
    bought: dict = field(default_factory=dict)
    dropped: list = field(default_factory=list)
    laid: list = None
    pairs_freed: dict = None
    carried: list = None

    over: list = None

    fined: list = None

@dataclass
class DepthRule:

    frac: Fraction = Fraction(1, 10)
    window: int = 4
    floor_usd: float = 10_000.0
    board_floor_usd: float = 10_000.0
    ceiling_usd: float = 1_000_000.0

    def limit(self, depth_usd, board=False) -> float:
        lo = self.board_floor_usd if board else self.floor_usd
        return float(min(self.ceiling_usd, max(lo, float(self.frac) * depth_usd)))

@dataclass
class AuctionRecord:

    ref: tuple
    bids: tuple
    prices: tuple
    bought: tuple
    nets: dict
    counter: tuple
    clearing: str = "plain"
    cut: tuple | None = None

    @staticmethod
    def make(ref, b, s, t, a, L, p, nets, counter, bought, order, clearing="plain", cut=None):
        bids = tuple((str(c), str(b[k]), int(s[k]), int(t[k]), int(a[k]), None if np.isnan(L[k]) else float(L[k]))
                     for k, c in enumerate(order))
        return AuctionRecord(tuple(float(x) for x in ref), bids, tuple(float(x) for x in p),
                             tuple(int(bought.get(c, 0)) for c in order),
                             {str(w): [int(x) for x in v] for w, v in nets.items()}, tuple(int(x) for x in counter),
                             clearing, None if cut is None else tuple(int(x) for x in cut))

def verify_record(rec: "AuctionRecord", n=len(CURRENCIES)) -> str | None:

    if not rec.bids:
        if any(rec.counter) or rec.nets or any(rec.bought):
            return "an empty round with fills"
        return None if tuple(rec.prices) == tuple(rec.ref) else "an empty round moved the prices"
    q = units(np.array(rec.ref))
    for o in rec.bids:
        if type(o[4]) is not int or o[4] < 0:
            return "a bid's amount is not a whole number of at least 0"

        why = order_why(o[1:4] + (max(o[4], 1), o[5]), n, q)
        if why:
            return "a bid breaks the order rules: " + why
    b = np.array([o[1] for o in rec.bids])
    s = np.array([o[2] for o in rec.bids], int)
    t = np.array([o[3] for o in rec.bids], int)
    a = np.array([o[4] for o in rec.bids], np.int64)
    L = np.array([np.nan if o[5] is None else o[5] for o in rec.bids], float)
    ref = np.array(rec.ref, float)
    if rec.clearing == "sum":
        from .sumclear import clear_sum
        p, _, ex = clear_sum(s, t, a, L, ref=ref)
    elif rec.clearing == "plain":
        p, _, ex = clear(s, t, a, L, ref=ref)
    else:
        return "unknown clearing"
    if tuple(float(x) for x in p) != tuple(rec.prices):
        return "prices differ"
    if rec.cut is not None:
        if len(rec.cut) != len(a):
            return "the cut back names other bids"
        a = np.array(cut_back(b, s, t, a, L, p, ex), np.int64)
        if tuple(int(x) for x in a) != tuple(rec.cut):
            return "the cut back differs"
    bought = fills(s, t, a, p, ex)[1].tolist()
    if tuple(int(x) for x in bought) != tuple(rec.bought):
        return "fills differ"
    nets, counter = settle(b, s, t, a, p, ex, n)
    if {str(w): [int(x) for x in v] for w, v in nets.items()} != rec.nets:
        return "nets differ"
    if tuple(int(x) for x in counter) != tuple(rec.counter):
        return "the counter's order differs"
    tot = [sum(v[k] for v in rec.nets.values()) + rec.counter[k] for k in range(n)]
    if any(tot):
        return "a currency does not net to zero"
    return None

class Counter:

    def __init__(self, allowance_usd=10_000.0, ref_major=REF_MAJOR, nodes=None, currency_cap_usd=None, lay_off=False,
                 pair_offset=True, residual_counts=False, residual_cap_usd=None, node_limits=None, funds=None,
                 auction_key: "AuctionKey | None" = None, system_first=False, system_full=False,
                 own_bids=False, sum_clear=False, round_atomic=False, record_check=False, round_only=False,
                 depth_follow=None, helper_settle=False, cut_back=False, bind_boxes=False,
                 helper_open=False, complaints=False):

        if own_bids and not lay_off:
            raise ValueError("own_bids needs lay_off")
        self.own = bool(own_bids)
        if auction_key is not None and ((lay_off and not own_bids) or residual_cap_usd is not None):
            raise ValueError("sealed openings are not combined with lay_off or the residual capacity (OPEN)")
        self.akey = auction_key
        if funds is not None:
            if not getattr(funds, "net_release", False):
                raise ValueError("the ruled counter's funds need net_release (model 50)")
            if (lay_off and not own_bids) or residual_cap_usd is not None:
                raise ValueError("funded bids are not combined with lay_off or the residual capacity (OPEN)")
        self.funds = funds

        if node_limits is not None and nodes is not None:
            raise ValueError("per-node limits replace the shadow allowance; not combined with nodes")
        if lay_off and currency_cap_usd is None:
            raise ValueError("laying off positions needs the breaker on positions (currency_cap_usd)")
        if residual_counts and not lay_off:
            raise ValueError("counting the residual against the breaker needs lay_off")
        if residual_cap_usd is not None and not lay_off:
            raise ValueError("the residual capacity needs lay_off")
        self.posted = ref_prices(ref_major)
        pairs = [(i, j) for i in range(len(CURRENCIES)) for j in range(i + 1, len(CURRENCIES))]
        self.allow = Allowance({pr: allowance_usd for pr in pairs})
        self.shadow = None if nodes is None else ShadowAllowance(pairs, nodes, int(allowance_usd * SHADOW_UNIT))
        self.ccap = None
        if currency_cap_usd is not None:
            caps = [int(Fraction(currency_cap_usd) / Fraction(r) * m) for r, m in zip(ref_major, MINOR)]
            self.ccap = CurrencyCap(caps, list(nodes) if nodes is not None else ["counter"])
        self.lock = threading.RLock()
        self.box_keys = {} if bind_boxes else None
        self.book = Book(posted=self.posted, funds=self.funds, auction_pk=self._apk(), bidder_keys=self.box_keys)
        self.queued = []
        self.last = None
        self.lay = bool(lay_off)

        if system_first and not lay_off:
            raise ValueError("system_first needs lay_off")
        self.sys_first = bool(system_first)

        if system_full and not system_first:
            raise ValueError("system_full needs system_first")
        if system_full and residual_cap_usd is not None:
            raise ValueError("system_full is not combined with the residual capacity (OPEN)")
        self.sys_full = bool(system_full)
        self.pair_off = bool(pair_offset)
        self.residual_pos = [0] * len(CURRENCIES)
        self.res_counts = bool(residual_counts)
        self.rcap = None
        if residual_cap_usd is not None:
            if residual_cap_usd < 0:
                raise ValueError("the residual capacity is not negative")
            self.rcap = [int(Fraction(residual_cap_usd) / Fraction(r) * m) for r, m in zip(ref_major, MINOR)]

        self.sum_clear = bool(sum_clear)
        self.sum_reports = []

        if round_atomic and funds is None:
            raise ValueError("round_atomic needs funds")
        self.round_atomic = bool(round_atomic)

        self.record_check = bool(record_check)

        if round_only and node_limits is None:
            raise ValueError("round_only needs node_limits")
        self.round_only = bool(round_only)

        if helper_settle and residual_cap_usd is not None:
            raise ValueError("helper_settle is not combined with the residual capacity (OPEN)")

        if helper_open and not hasattr(auction_key, "nodes"):
            raise ValueError("helper_open needs a threshold auction key (auctionkey.ThresholdAuctionKey)")
        self.helper_open = bool(helper_open)
        self.open_reports = []

        if complaints and (not record_check or not hasattr(auction_key, "nodes")):
            raise ValueError("complaints need record_check and a threshold auction key")
        self.complaints = bool(complaints)
        self.round_no = 0
        if self.complaints:
            from .complaint import Committee
            self.committee = Committee()
        self.bad_open_helpers = None
        self.helper_settle = bool(helper_settle)
        self.help_reports = []

        if cut_back and residual_cap_usd is not None:
            raise ValueError("cut_back is not combined with the residual capacity (OPEN)")
        self.cut = bool(cut_back)

        if bind_boxes and (funds is None or auction_key is None):
            raise ValueError("bind_boxes needs funds and auction_key")
        if bind_boxes and not hasattr(funds, "release"):
            raise ValueError("bind_boxes is not combined with hidden funds (OPEN)")
        if bind_boxes:
            from nacl.signing import SigningKey
            self._queue_key = SigningKey.generate()
        self.depth = depth_follow
        self.depth_seen = {}
        self.limits = node_limits
        self.last_sigs = None
        if self.limits is not None:
            self.limits.new_round(units(self.posted))

    def _apk(self):
        return None if self.akey is None else self.akey.pk

    def _value(self, sell, buy, amount):
        pair, sign = ((sell, buy), 1.0) if sell < buy else ((buy, sell), -1.0)
        return pair, sign * amount * self.posted[sell]

    def check(self, sell, buy, amount):
        why = order_why(("payment", sell, buy, amount, None), len(CURRENCIES), units(self.posted))
        if why:
            raise ValueError("bad conversion: " + why)

    def _shadow_value(self, sell, buy, amount):

        pair, sign = ((sell, buy), 1) if sell < buy else ((buy, sell), -1)
        x = amount * units(self.posted)[sell]
        per = SCALE // SHADOW_UNIT
        return pair, sign * (-(-x // per))

    def quote(self, sell, buy, amount, node=None, jury=None):

        with self.lock:
            self.check(sell, buy, amount)
            q = units(self.posted)
            out = amount * q[sell] // q[buy]
            if self.limits is not None and jury is None:
                raise ValueError("per-node limits are on: name the jury that signs the conversion")
            if self.shadow is not None and node is None:
                raise ValueError("the shadow allowance is on: name the node making the conversion")
            cc = None
            if self.ccap is not None:
                cc = (node if self.shadow is not None else "counter", sell, amount, buy, out)
                if not self.ccap.convert(*cc):
                    return None, None
            if self.limits is not None:
                cid, sigs, enough = self.limits.sign(jury, sell, buy, amount)
                if not enough:
                    if cc is not None:
                        self.ccap.undo(*cc)
                    return None, None
                self.last_sigs = (cid, sigs)
                return out, ("limits", cid) if cc is None else ("limits", cid, cc)
            token = self._take_pair(sell, buy, amount, node)
            if token is None:
                if cc is not None:
                    self.ccap.undo(*cc)
                return None, None
            return out, (token if cc is None else ("cc", cc, token))

    def _take_pair(self, sell, buy, amount, node):

        if self.shadow is not None:
            pair, v = self._shadow_value(sell, buy, amount)
            if not self.shadow.convert(node, pair, v):
                return None
            return ("shadow", node, pair, v)
        token = self._value(sell, buy, amount)
        if not self.allow.convert(*token):
            return None
        return token

    def _follow_depth(self, book, b, s, t, a, L):

        rule = self.depth
        n = len(CURRENCIES)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        got = {pr: 0.0 for pr in pairs}
        ref = self._depth_ref
        for k in range(len(a)):
            if np.isnan(L[k]) or str(b[k]) == "counter":
                continue
            r = ref[s[k]] / ref[t[k]]
            if abs(L[k] / r - 1) <= BAND:
                got[(min(s[k], t[k]), max(s[k], t[k]))] += float(a[k]) * float(ref[s[k]])
        lim = {}
        for pr in pairs:
            h = self.depth_seen.setdefault(pr, [])
            h.append(got[pr])
            del h[:-rule.window]
            lim[pr] = rule.limit(sum(h) / len(h))
        self.depth_limits = lim
        if self.limits is not None:
            from .fxlimit import node_limit_usd
            cap = rule.limit(sum(sum(h) / len(h) for h in self.depth_seen.values()), board=True)
            self.limits.cap = Fraction(int(cap))
            self.limits.limit_usd = node_limit_usd(self.limits.cap, self.limits.signers, len(self.limits.nodes))
        elif self.shadow is not None:
            self.shadow.floor_pair = {pr: int(Fraction(v) * SHADOW_UNIT) for pr, v in lim.items()}
        else:
            with self.allow.lock:
                for pr, v in lim.items():
                    self.allow.cap[pr] = float(v)

    def current(self, token) -> bool:

        if not self.round_only or token is None or token[0] != "limits":
            return True
        with self.lock:
            return token[1].startswith(f"r{self.limits.round}c")

    def cancel(self, token):
        with self.lock:
            if token[0] == "limits":
                if len(token) > 2:
                    self.ccap.undo(*token[2])
                return
            if token[0] == "cc":
                self.ccap.undo(*token[1])
                token = token[2]
            self._cancel_pair(token)

    def _cancel_pair(self, token):
        if token[0] == "shadow":
            self.shadow.undo(*token[1:])
        else:
            self.allow.undo(*token)

    def bounds(self, sell, buy, amount, band=BAND):

        q = units(self.posted)
        x = Fraction(amount * q[sell], q[buy])
        lo = (Fraction(1) if sell == 0 else 1 - Fraction(band)) / (Fraction(1) if buy == 0 else 1 + Fraction(band))
        hi = (Fraction(1) if sell == 0 else 1 + Fraction(band)) / (Fraction(1) if buy == 0 else 1 - Fraction(band))
        return math.floor(x * lo * (1 - Fraction(1, 10**9))), math.ceil(x * hi * (1 + Fraction(1, 10**9)))

    def inventory(self):

        net = [self.ccap.net(c) for c in range(len(CURRENCIES))]
        if self.res_counts:
            net = [n + r for n, r in zip(net, self.residual_pos)]
        q = units(self.posted)
        need = {j: -net[j] for j in range(len(net)) if net[j] < 0}
        out = []
        for i in range(len(net)):
            have = net[i]
            for j in sorted(need):
                if have <= 0 or need[j] <= 0:
                    continue
                cap = MAX_ORDER_USD * SCALE // q[i]
                a = min(have, cap, need[j] * q[j] // q[i])
                while a > 0 and self.bounds(i, j, a)[1] > need[j]:
                    a -= max(1, a // 10**4)
                if a <= 0:
                    continue
                out.append((i, j, a, None if self.sys_first else q[i] / q[j]))
                have -= a
                need[j] -= self.bounds(i, j, a)[1]
        return out

    def _offset_pairs(self, parts, p):

        q = units(p)
        freed = {}
        for h in self.ccap.holders:
            flat = all(x == 0 for x in self.ccap.pos[h])
            if self.shadow is not None:
                per = SCALE // SHADOW_UNIT
                budget = {k: (1 if parts[k][h] > 0 else -1) * (abs(parts[k][h]) * q[k] // per)
                          for k in range(len(parts)) if parts[k].get(h)}
                pos = dict(self.shadow.pos[h])
                got = pair_offsets(pos, budget)
                if flat:
                    got = {pr: abs(e) for pr, e in pos.items() if e}
                for pr, d in got.items():
                    self.shadow.offset(h, pr, d)
            else:
                budget = {k: (1 if parts[k][h] > 0 else -1) * float(Fraction(abs(parts[k][h]) * q[k], SCALE))
                          for k in range(len(parts)) if parts[k].get(h)}
                got = pair_offsets(dict(self.allow.pos), budget)
                if flat:
                    got = {pr: abs(e) for pr, e in self.allow.pos.items() if e}
                for pr, d in got.items():
                    self.allow.offset(pr, d)
            if got:
                freed[h] = got
        return freed

    def _would_lay(self, c, x):

        sign = 1 if x < 0 else -1
        mags = sum(max(0, sign * self.ccap.pos[h][c]) for h in self.ccap.holders)
        return -sign * min(abs(int(x)), mags)

    def _clear(self, s, t, a, L):

        if self.sum_clear:
            from .sumclear import clear_sum
            return clear_sum(s, t, a, L, ref=self.posted, report=self.sum_reports)
        return clear(s, t, a, L, ref=self.posted)

    def _run(self, b, s, t, av, L, inv_idx):

        p, _, ex = self._clear(s, t, av, L)
        nets, counter = settle(b, s, t, av, p, ex)
        bought = fills(s, t, av, p, ex)[1].tolist()
        held = list(counter)
        for k in inv_idx:
            if bought[k]:
                held[s[k]] -= int(av[k])
                held[t[k]] += bought[k]
        res = [self.residual_pos[k] + held[k] - self._would_lay(k, held[k]) for k in range(len(held))]
        return p, ex, nets, counter, bought, res

    def _over(self, res):

        return [k for k, r in enumerate(res) if abs(r) > self.rcap[k] and abs(r) > abs(self.residual_pos[k])]

    def _carry(self, b, s, t, a, L, inv_idx):

        av = a.copy()
        run = self._run(b, s, t, av, L, inv_idx)
        carried = {}

        def heavy(r, k, sg):

            x = sg * r[5][k]
            return x > self.rcap[k] and x > abs(self.residual_pos[k])

        for _ in range(4 * len(av) + 4):
            bad = self._over(run[5])
            if not bad:
                return av, run, carried, []
            k = bad[0]
            heavy_sell = run[5][k] > 0
            sg = 1 if heavy_sell else -1
            side = [i for i in range(len(av)) if b[i] != "counter" and av[i] > 0
                    and (s[i] == k if heavy_sell else t[i] == k)]
            cand = [i for i in side if np.isnan(L[i])] or side
            if not cand:
                return av, run, carried, bad
            i = max(cand)
            full = int(av[i])
            av[i] = 0
            r0 = self._run(b, s, t, av, L, inv_idx)
            lo, hi, best = 0, full, r0
            if not heavy(r0, k, sg):
                while hi - lo > 1:
                    m = (lo + hi) // 2
                    av[i] = m
                    r = self._run(b, s, t, av, L, inv_idx)
                    if heavy(r, k, sg):
                        hi = m
                    else:
                        lo, best = m, r
            av[i] = lo
            run = best
            carried[i] = carried.get(i, 0) + full - lo
        return av, run, carried, self._over(run[5])

    def _net_now(self):
        net = [self.ccap.net(c) for c in range(len(CURRENCIES))]
        if self.res_counts:
            net = [n + r for n, r in zip(net, self.residual_pos)]
        return net

    def _size_full(self, s, t, a, L, idx):

        net = self._net_now()
        used = [0]

        def run(v):
            p, _, ex = self._clear(s, t, v, L)
            used[0] += 1
            sold, bought = fills(s, t, v, p, ex)
            got, gave = [0] * len(net), [0] * len(net)
            for k in idx:
                gave[s[k]] += int(sold[k])
                got[t[k]] += int(bought[k])
            fit = all(gave[c] <= max(0, net[c]) and got[c] <= max(0, -net[c]) for c in range(len(net)))
            return fit, units(p)

        fit, q = run(a)
        if not fit:
            return a, used[0]
        q0 = units(self.posted)
        good = a.copy()
        for _ in range(4):
            v = good.copy()
            have = [max(0, x) for x in net]
            need = [max(0, -x) for x in net]
            for k in idx:
                i, j = int(s[k]), int(t[k])
                most = ((need[j] + 1) * q[j] - 1) // q[i]
                x = max(int(good[k]), min(have[i], most, MAX_ORDER_USD * SCALE // q0[i]))
                v[k] = x
                have[i] -= x
                need[j] -= x * q[i] // q[j]
            if all(int(v[k]) == int(good[k]) for k in idx):
                break
            fit, q1 = run(v)
            if fit:
                good, q = v, q1
                continue
            lo, hi = 0, 1 << 20
            step = [int(v[k]) - int(good[k]) for k in idx]
            tol = max(1, max(step) // 10**6)
            best = None
            while hi - lo > 1 and (hi - lo) * max(step) > (tol << 20):
                m = (lo + hi) // 2
                w = good.copy()
                for k, d in zip(idx, step):
                    w[k] = int(good[k]) + d * m // (1 << 20)
                f2, q2 = run(w)
                if f2:
                    lo, best = m, (w, q2)
                else:
                    hi = m
            if best is not None:
                good, q = best
            break
        return good, used[0]

    def queue(self, payer, sell, buy, amount):

        with self.lock:
            if self.box_keys is not None:
                self.box_keys.setdefault(payer, bytes(self._queue_key.verify_key))
                bid = self.book.commit(payer, sell, buy, amount, signer=self._queue_key)
            else:
                bid = self.book.commit(payer, sell, buy, amount)
            self.queued.append(bid)
            return bid

    def register(self, bidder, verify_key: bytes):

        if self.box_keys is None:
            raise ValueError("boxes are not bound (bind_boxes off)")
        if self.box_keys.setdefault(bidder, bytes(verify_key)) != bytes(verify_key):
            raise ValueError("the bidder already has another key")

    def convert(self, payer, sell, buy, amount, node=None, jury=None):

        out, _ = self.quote(sell, buy, amount, node, jury)
        if out is not None:
            return Conversion(True, out)
        return Conversion(False, 0, self.queue(payer, sell, buy, amount))

    def ctx(self) -> str:

        return f"auction round {self.round_no}"

    def receipt(self, c) -> bytes:

        if not self.complaints:
            raise ValueError("receipts need Counter(complaints=True)")
        from .complaint import receipt_msg
        with self.lock:
            if c not in self.book.sealed or self.book.closed:
                raise ValueError("no sealed bid under that commitment in the open book")
            return self.committee.sign(receipt_msg(self.ctx(), c, self.book.sealed[c]))

    def auction(self, extra=()):

        with self.lock:
            book, dropped = self.book, []
            self._depth_ref = self.posted
            inv = []
            if self.lay:
                for i, j, a, lim in self.inventory():
                    c, o = (book.commit("counter", i, j, a, lim, own=True) if self.own
                            else book.commit("counter", i, j, a, lim))
                    inv.append((c, o, i, j, a))
            book.close()
            if self.akey is not None:
                if extra:
                    raise ValueError("with sealed openings the auction opens the bids itself; extra is not taken")
                if self.helper_open:
                    dropped.extend(book.open_sealed(self.akey, helped=True, bad_helpers=self.bad_open_helpers))
                    self.open_reports.append(book.open_report)
                else:
                    dropped.extend(book.open_sealed(self.akey))
            held_back = []
            mine = [] if self.akey is not None and not self.own else [(c, o) for c, o, *_ in inv]
            if self.sys_first:
                mine, rest = [], mine
            outside = [] if self.akey is not None else list(self.queued) + list(extra)
            for x in mine + outside:
                try:
                    c, o = x
                    book.open(c, o)
                except Exception as e:
                    dropped.append((x, str(e)))
            if self.sys_first:

                for c, o in rest:
                    if any(w != "counter" and si == o[2] and ti == o[1] for w, si, ti, *_ in book.opened):
                        book.open(c, o)
                    else:
                        held_back.append(c)
            fined = book.penalize_unopened()
            b, s, t, a, L = book.arrays()
            sized = None
            if self.sys_full and len(a) and inv:
                inv_c = {c for c, *_ in inv}
                idx = [k for k, c in enumerate(book.order) if c in inv_c]
                if idx:
                    a0 = a.copy()
                    a, n_clear = self._size_full(s, t, a, L, idx)
                    sized = [(book.order[k], int(s[k]), int(t[k]), int(a0[k]), int(a[k])) for k in idx]
                    amt = {book.order[k]: int(a[k]) for k in idx}
                    inv = [(c, o, i, j, amt.get(c, x)) for c, o, i, j, x in inv]
            carried, over, av = {}, [], a
            cut_list = []
            if len(a) and self.rcap is not None:
                inv_c = {c for c, *_ in inv}
                inv_idx = [k for k, c in enumerate(book.order) if c in inv_c]
                av, run, carried, over = self._carry(b, s, t, a, L, inv_idx)
                p, ex, nets, counter, bl, _ = run
                bought = dict(zip(book.order, bl))
            elif len(a):
                p, _, ex = self._clear(s, t, a, L)
                ac = a
                if self.cut:
                    ac = np.array(cut_back(b, s, t, a, L, p, ex), np.int64)
                    cut_list = [(book.order[k], int(a[k]), int(ac[k])) for k in range(len(a)) if ac[k] != a[k]]
                if self.helper_settle:
                    from .helpsettle import settle_helped
                    nets, counter, bl, _, rep = settle_helped(b, s, t, ac, L, p)
                    self.help_reports.append(rep)
                    bought = dict(zip(book.order, bl))
                else:
                    nets, counter = settle(b, s, t, ac, p, ex)
                    bought = dict(zip(book.order, fills(s, t, ac, p, ex)[1].tolist()))
                if self.funds is not None:
                    book.settle_funds(p, ex, atomic=self.round_atomic, nets=nets if self.round_atomic else None,
                                      amounts=ac if self.cut else None)
            else:
                p, nets, counter, bought = self.posted.copy(), {}, [0] * len(CURRENCIES), {}
            record = None
            if self.record_check:
                ref = self.posted
                if len(a):
                    ab, as_, at, aa, aL = b, s, t, (av if self.rcap is not None else a), L
                else:
                    ab, as_, at, aa, aL = book.arrays()
                record = AuctionRecord.make(ref, ab, as_, at, aa, aL, p, nets, counter, bought, book.order,
                                            "sum" if self.sum_clear else "plain",
                                            cut=ac if (self.cut and len(a)) else None)
            if self.depth is not None:
                self._follow_depth(book, b, s, t, av, L)
            signed = None
            if self.complaints and record is not None:
                from .complaint import SignedRecord
                from .helpopen import helper_open
                failed = tuple((c, w) for c, w in dropped if isinstance(c, str) and c in book.sealed)
                shares = {}
                for c, _ in failed:
                    parts, _o = helper_open(self.akey, book.sealed[c])
                    if len(parts) == self.akey.t:
                        shares[c] = parts
                signed = SignedRecord(self.ctx(), record, failed, shares)
                signed.sig = self.committee.sign(signed.msg())
            self.round_no += 1
            self.posted = p
            self.book, self.queued = Book(posted=p, funds=self.funds, auction_pk=self._apk(),
                                          bidder_keys=self.box_keys), []
            self.last = Auction(p, nets, counter, bought, dropped, fined=fined if self.funds is not None else None)
            self.last.held_back = held_back
            self.last.cut = (cut_list if len(a) else []) if self.cut else None
            self.last.record = record
            self.last.signed = signed
            if record is not None:
                why = verify_record(record)
                self.last.record_ok, self.last.record_why = why is None, why
            self.last.sized = sized
            if sized is not None:
                self.last.sized_clears = n_clear
            if self.rcap is not None:

                self.last.carried, self.last.over = [], list(over)
                for k, x in sorted(carried.items()):
                    nb = self.book.commit(str(b[k]), int(s[k]), int(t[k]), x, None if np.isnan(L[k]) else float(L[k]))
                    self.queued.append(nb)
                    self.last.carried.append((book.order[k], str(b[k]), int(s[k]), int(t[k]), int(av[k]), x, nb))
            if self.lay:

                held = list(counter)
                for c, _, i, j, a in inv:
                    if bought.get(c):
                        held[i] -= a
                        held[j] += bought[c]
                self.last.laid = [0] * len(CURRENCIES)
                parts = []
                for k, x in enumerate(held):
                    pk = {}
                    done = self.ccap.lay_off(k, x, pk)
                    parts.append(pk)
                    self.last.laid[k] = done
                    self.residual_pos[k] += x - done
                    if self.res_counts:
                        self.ccap.set_outside(k, self.residual_pos[k])
                self.last.pairs_freed = self._offset_pairs(parts, p) if self.pair_off else {}

            if self.shadow is not None:
                self.shadow.new_era()
            if self.limits is not None:
                self.limits.new_round(units(p))
            return p, nets, counter

def default_counter(balances: dict | None = None, key=None, hidden: bool = False, **kw) -> "Counter":

    if key is None:
        from .auctionkey import ThresholdAuctionKey
        key = ThresholdAuctionKey(7, 5)
    if hidden:
        from .prefund_zk import HiddenFunds
        funds = HiddenFunds(dict(balances or {}), net_release=True, min_fine=1)
    else:
        funds = Funds(dict(balances or {}), net_release=True, min_fine=1)
    cfg = dict(allowance_usd=10_000.0, currency_cap_usd=10_000.0, lay_off=True, system_first=True, system_full=True,
               own_bids=True, funds=funds, auction_key=key)
    cfg.update(kw)
    return Counter(**cfg)
