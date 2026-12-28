import hashlib
import heapq
import random

from nacl.exceptions import BadSignatureError
from nacl.signing import SigningKey, VerifyKey

from . import core

DIFFUSER, RELAY = "diffuser", "relay"

def evidence_id(a: bytes, b: bytes) -> bytes:

    x, y = sorted([bytes(a), bytes(b)])
    return hashlib.sha256(b"ecash2-evidence" + len(x).to_bytes(8, "big") + x + y).digest()

def notice_check(P, roster):

    def check(a, b):
        named = core.read_notice(P, roster, a, b)
        return bool(named)
    return check

class Overlay:
    def __init__(self, nodes, out_degree=8, seed=None):
        rnd = random.Random(seed)
        self.nodes = list(nodes)
        self.out = {}
        self.nbrs = {x: set() for x in self.nodes}
        for x in self.nodes:
            peers = rnd.sample([y for y in self.nodes if y != x], min(out_degree, len(self.nodes) - 1))
            self.out[x] = peers
            for y in peers:
                self.nbrs[x].add(y)
                self.nbrs[y].add(x)

    def reachable(self, start, allowed):

        seen, todo = {start}, [start]
        while todo:
            x = todo.pop()
            for y in self.nbrs[x]:
                if y in allowed and y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

class Spreader:

    def __init__(self, overlay, check, behavior=None, q=0.1, relays=2, hop=(0.05, 0.15), timer_mean=4.0,
                 seed=None, stem=True):
        self.g, self.check, self.q, self.hop, self.timer_mean, self.stem_on = overlay, check, q, hop, timer_mean, stem
        self.rnd = random.Random(seed)
        self.behavior = behavior or {}
        self.mode, self.relays, self.map, self.own = {}, {}, {}, {}
        for x in self.g.nodes:
            self.mode[x] = DIFFUSER if self.rnd.random() < q else RELAY
            outs = self.g.out[x]
            self.relays[x] = self.rnd.sample(outs, min(relays, len(outs)))
            self.own[x] = self.rnd.choice(self.relays[x])
        self.q_events, self.seq = [], 0
        self.got = {}
        self.fluffed = set()
        self.stemmed = set()
        self.verdict = {}
        self.blobs = {}
        self.spy_log = []
        self.sent = 0
        self.checks = 0

    def _at(self, t, kind, node, sender, mid):
        self.seq += 1
        heapq.heappush(self.q_events, (t, self.seq, kind, node, sender, mid))

    def _delay(self):
        return self.rnd.uniform(*self.hop)

    def _send(self, now, kind, to, frm, mid):
        self.sent += 1
        self._at(now + self._delay(), kind, to, frm, mid)

    def _ok(self, x, mid):
        if (x, mid) not in self.verdict:
            self.checks += 1
            try:
                self.verdict[(x, mid)] = bool(self.check(*self.blobs[mid]))
            except Exception:
                self.verdict[(x, mid)] = False
        return self.verdict[(x, mid)]

    def inject(self, origin, a, b, t=0.0):

        mid = evidence_id(a, b)
        self.blobs.setdefault(mid, (bytes(a), bytes(b)))
        self._at(t, "origin", origin, None, mid)
        return mid

    def run(self, until=float("inf")):
        while self.q_events and self.q_events[0][0] <= until:
            t, _, kind, x, frm, mid = heapq.heappop(self.q_events)
            getattr(self, "_on_" + kind)(t, x, frm, mid)

    def _first(self, t, x, frm, phase, mid):
        if (x, mid) not in self.got:
            self.got[(x, mid)] = t
            if self.behavior.get(x) == "spy":
                self.spy_log.append((t, x, frm, phase, mid))

    def _on_origin(self, t, x, frm, mid):
        self.got.setdefault((x, mid), t)
        if not self._ok(x, mid):
            return
        if not self.stem_on:
            return self._fluff(t, x, None, mid)
        self.stemmed.add((x, mid))
        self._send(t, "stem", self.own[x], x, mid)
        self._at(t + self.rnd.expovariate(1 / self.timer_mean), "timer", x, None, mid)

    def _on_stem(self, t, x, frm, mid):
        self._first(t, x, frm, "stem", mid)
        if self.behavior.get(x) == "drop" or (x, mid) in self.fluffed or (x, mid) in self.stemmed:
            return
        if not self._ok(x, mid):
            return
        if self.mode[x] == DIFFUSER:
            return self._fluff(t, x, frm, mid)
        self.stemmed.add((x, mid))
        k = (x, frm)
        if k not in self.map:
            self.map[k] = self.rnd.choice(self.relays[x])
        self._send(t, "stem", self.map[k], x, mid)
        self._at(t + self.rnd.expovariate(1 / self.timer_mean), "timer", x, None, mid)

    def _on_timer(self, t, x, frm, mid):
        if (x, mid) not in self.fluffed:
            self._fluff(t, x, None, mid)

    def _fluff(self, t, x, frm, mid):
        if (x, mid) in self.fluffed:
            return
        self.fluffed.add((x, mid))
        for y in self.g.nbrs[x]:
            if y != frm:
                self._send(t, "fluff", y, x, mid)

    def _on_fluff(self, t, x, frm, mid):
        self._first(t, x, frm, "fluff", mid)
        if (x, mid) in self.fluffed or self.behavior.get(x) == "drop":
            self.fluffed.add((x, mid))
            return
        if not self._ok(x, mid):
            self.fluffed.add((x, mid))
            return
        self._fluff(t, x, frm, mid)

    def holders(self, mid):
        return {x for (x, m) in self.got if m == mid}

    def first_spy_guess(self, mid):

        rows = sorted(r for r in self.spy_log if r[4] == mid)
        return rows[0][2] if rows else None

def fresh_address():

    sk = SigningKey.generate()
    return sk, sk.verify_key.encode()

def redeem_msg(address: bytes, account: str) -> bytes:
    return core.H("ecash2-share-redeem", address, account)

class Board:

    def __init__(self, P, roster, share=(1, 10)):
        self.P, self.roster, self.share = P, roster, share
        self.owed = {}
        self.paid = {}
        self.records = []
        self.shares_total = 0
        self.apart = bool(getattr(P, "board_bounty_apart", False))

        self.set_amount = P.bounty_set if core.bounty_set_on(P) else 0
        if self.set_amount:
            self.apart = True

    def fund(self) -> int:

        return self.roster.burned if self.apart else self.roster.burned - self.shares_total

    def present(self, a: bytes, b: bytes, address: bytes) -> dict:

        try:
            VerifyKey(bytes(address))
        except Exception:
            raise core.Refused("the address is not a public key")
        if len(bytes(address)) != 32:
            raise core.Refused("the address is not a public key")
        named = core.read_notice(self.P, self.roster, a, b)
        if not named:
            raise core.Refused("not evidence: no seat signed or accepted both bodies of one head")
        try:
            tenure = core.check_epoch(self.P, self.roster, core.deser(a).spent_head())
        except (core.Refused, Exception):
            raise core.Refused("the evidence names no epoch whose keys can judge it")
        with self.roster.burn_lock:
            fresh = [s for s in named if not core.is_burned(self.roster, s, tenure)]
            if not fresh:
                return {"burned": 0, "share": 0, "named": named, "removed": [], "why": "already removed"}
            r = core.burn(self.roster, fresh, epoch=tenure)
            share = r["burned"] * self.share[0] // self.share[1]
            if self.set_amount:
                share = self.set_amount if r["burned"] > 0 else 0

                share = min(share, max(r["burned"] - 1, 0))
            addr = bytes(address)
            self.owed[addr] = self.owed.get(addr, 0) + share
            self.shares_total += share
            rec = {"evidence": evidence_id(a, b).hex(), "removed": sorted(fresh), "burned": r["burned"],
                   "share": share, "address": addr.hex(), "epoch": tenure}
            self.records.append(rec)
        return {"burned": r["burned"], "share": share, "named": named, "removed": sorted(fresh)}

    def redeem(self, lab, address: bytes, account: str, sig: bytes) -> dict:

        addr = bytes(address)
        try:
            VerifyKey(addr).verify(redeem_msg(addr, account), bytes(sig))
        except (BadSignatureError, ValueError, TypeError):
            raise core.Refused("the claim is not signed by the address's key")
        with self.roster.burn_lock:
            amount = self.owed.pop(addr, 0)
            if amount <= 0:
                raise core.Refused("nothing owed at this address (never owed, or paid already)")
            self.paid[addr] = self.paid.get(addr, 0) + amount
            if self.apart:
                self.roster.bounty_paid = getattr(self.roster, "bounty_paid", 0) + amount
                got = core.fund_bounty(self.P, self.roster, f"board:{addr.hex()}:{self.paid[addr]}", amount)
                if self.set_amount and got is not None:
                    amount = got["paid"]
                    if amount <= 0:
                        raise core.Refused("the fund holds nothing now; the bounty is recorded unpaid")
        return lab.wire(account, amount, rail="FUND")
