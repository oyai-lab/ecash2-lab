import math
import os
import threading
from dataclasses import dataclass, field

from nacl.exceptions import BadSignatureError

from .core import H, canon, Refused

FAMILIES = ("coin", "wire")

@dataclass
class CellParams:
    rotten: float = 0.25
    fail_odds: float = 1e-9
    redraw_every: int = 8
    replace_per_epoch: int = 2
    ops_per_cell: int = 1_000_000
    min_cells: int = 1
    size: int | None = None
    node_size: int | None = None
    ring_size: int | None = None

def _lc(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)

def break_odds(N: int, F: int, k: int) -> float:

    if k <= 0 or k > N:
        return 1.0
    t = -(-k // 3)
    s = 0.0
    for i in range(t, min(k, F) + 1):
        s += math.exp(_lc(F, i) + _lc(N - F, k - i) - _lc(N, k))
    return min(1.0, s)

def safety_floor(N: int, rotten: float, fail_odds: float) -> int | None:

    if not 0 <= rotten < 1 / 3 or N <= 0:
        return None
    F = int(rotten * N)

    def ok(k):
        return all(break_odds(N, F, x) <= fail_odds for x in range(k, min(N, k + 2) + 1))
    if not ok(N):
        return None
    lo, hi = 1, N
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    while lo > 1 and ok(lo - 1):
        lo -= 1
    return lo

class Ledger:

    def __init__(self, name: str):
        self.name = name
        self.lock = threading.Lock()
        self.accounts: dict = {}

        self.consumed: dict = {}
        self.log: dict = {}
        self.ops: int = 0
        self.closed = False

    def note(self, epoch: int, *entry, count: bool = True):
        prev = self.log.get(epoch, H("cell-log-start", self.name, epoch).hex())
        self.log[epoch] = H("cell-log", prev, canon(list(entry))).hex()
        self.ops += 1 if count else 0

    def root(self, epoch: int) -> str:
        return self.log.get(epoch, H("cell-log-start", self.name, epoch).hex())

class Cells:

    def __init__(self, roster, cp: CellParams | None = None):
        self.roster, self.cp = roster, cp or CellParams()
        self.lock = threading.RLock()
        self.period_lock = threading.Lock()
        self.beacons: dict = {}
        self.kind: dict = {}
        self._layout: dict = {}
        self._committees: dict = {}
        self._single: dict = {}
        self.ledgers: dict = {}
        self.ring_ledger = Ledger("ring")
        self.period_live = None
        self.load_seen: dict = {}
        self.epoch_record: dict = {}
        self.handovers: list = []
        self.checks = {"sig_verifies": 0}

    def attach(self):
        self.roster.cells = self
        with self.roster.lock:
            self.roster.epoch_hooks.append(self._on_epoch)
        self._ensure_period(self.period(self.roster.current()))
        return self

    def _on_epoch(self, e: int) -> bool:

        if getattr(self.roster, "cells", None) is not self:
            return False
        self.beacon(e)
        if e >= 1:
            self.seal(e - 1)
        self._ensure_period(self.period(e))
        return True

    def beacon(self, e: int) -> bytes:
        with self.lock:
            b = self.beacons.get(e)
            if b is None:
                b = self.beacons[e] = os.urandom(32)
            return b

    def root(self, e: int) -> bytes:

        return H("cells-root", self.roster.digest(e), self.beacon(e))

    def prev_root(self, e: int) -> bytes:
        return self.root(e - 1) if e >= 1 else H("cells-genesis", self.root(0))

    def period(self, e: int) -> int:
        return e // max(1, self.cp.redraw_every)

    def seats(self, e: int) -> list:
        return sorted(s for s in self.roster.epochs[e] if s not in self.roster.tombstoned)

    def floor(self, e: int) -> int | None:
        return safety_floor(len(self.seats(e)), self.cp.rotten, self.cp.fail_odds)

    def layout(self, p: int) -> dict:

        with self.lock:
            lay = self._layout.get(p)
            if lay is not None:
                return lay
            e0 = p * max(1, self.cp.redraw_every)
            N = len(self.seats(e0))
            fl = self.floor(e0)
            k = self.cp.size if self.cp.size is not None else fl
            lay = {"k": k, "floor": fl, "N": N}
            for fam in FAMILIES:
                if k is None or fl is None or k < fl:
                    lay[fam] = 0
                    continue
                most = max(1, N // k)
                seen = self.load_seen.get(p - 1)
                if seen is None and self.period_live == p - 1:
                    seen = {f: sum(l.ops for (g, _), l in self.ledgers.items() if g == f) for f in FAMILIES}
                load = (seen or {}).get(fam, 0)
                want = max(self.cp.min_cells, math.ceil(load / max(1, self.cp.ops_per_cell)))
                lay[fam] = max(1, min(most, want))
            self._layout[p] = lay
            return lay

    def family_of(self, account: str) -> str:
        return self.kind.get(account, "coin")

    def set_kind(self, account: str, kind: str):

        if kind not in FAMILIES:
            raise Refused("no such family of cells")
        with self.lock:
            was = self.kind.get(account)
            if was is not None and was != kind:
                raise Refused("an account's family of cells is fixed at its opening")
            self.kind[account] = kind

    def cell_of(self, account: str, e: int) -> tuple:
        fam = self.family_of(account)
        p = self.period(e)
        n = self.layout(p)[fam]
        if n == 0:
            return fam, None
        seed = self.prev_root(p * max(1, self.cp.redraw_every))
        return fam, int.from_bytes(H("cell", fam, seed, account)[:8], "big") % n

    def committees(self, fam: str, e: int) -> tuple:

        with self.lock:
            got = self._committees.get((fam, e))
            if got is not None:
                return got
            p = self.period(e)
            lay = self.layout(p)
            k, n = lay["k"], lay[fam]
            e0 = p * max(1, self.cp.redraw_every)
            seats = self.seats(e)
            if n == 0:
                got = ([], list(seats))
            elif e == e0:
                seed = self.prev_root(e)
                ranked = sorted(seats, key=lambda s: H("cell-draw", fam, seed, s))
                got = ([ranked[i * k:(i + 1) * k] for i in range(n)], ranked[n * k:])
            else:
                prev, spares = self.committees(fam, e - 1)
                live = set(seats)
                seed = self.prev_root(e)
                on = {s for c in prev for s in c}
                spares = sorted({s for s in spares if s in live} | {s for s in seats if s not in on},
                                key=lambda s: H("cell-spare", fam, seed, s))
                out, new = [], []
                for i, c in enumerate(prev):
                    stay = [s for s in c if s in live]
                    leave = sorted(stay, key=lambda s: H("cell-out", fam, i, seed, s))[:self.cp.replace_per_epoch]
                    stay = [s for s in stay if s not in leave]
                    need = k - len(stay)
                    spares.sort(key=lambda s: H("cell-in", fam, i, seed, s))
                    join, spares = spares[:need], spares[need:]
                    new.append(sorted(stay + join))
                    out += leave
                got = (new, sorted(set(spares) | set(out)))
            self._committees[(fam, e)] = got
            return got

    def committee(self, fam: str, idx: int, e: int) -> list:
        cs, _ = self.committees(fam, e)
        return cs[idx] if idx is not None and 0 <= idx < len(cs) else []

    def _tiers_staff(self):

        tp = getattr(self.roster, "tier_pools", None)
        if tp is not None and tp.staff_committees and getattr(tp.P, "tier_pools", False):
            return tp
        return None

    def account_committee(self, account: str, fam: str, idx, e: int) -> tuple:

        tp = self._tiers_staff()
        floor = self.layout(self.period(e))["floor"]
        if tp is None:
            return self.committee(fam, idx, e), floor
        t = tp.tier_of_account(account)
        members = tp.committee(self.roster, "account:" + t, e) or []
        n_t = sum(1 for _, (tt, _) in tp.layout(self.roster, e)["seat"].items() if tt == t)
        ft = safety_floor(n_t, self.cp.rotten, self.cp.fail_odds) if n_t else None
        least = None if floor is None or ft is None else max(floor, ft)
        return members, least

    def ring_committee(self, e: int) -> list:

        tp = self._tiers_staff()
        if tp is not None:
            with self.lock:
                got = self._single.get(("ring-tier", e))
                if got is None:
                    k = self.cp.ring_size if self.cp.ring_size is not None else self.layout(self.period(e))["k"]
                    on = {x for c in tp.committees(self.roster, e).values() for x in c}
                    seed = self.prev_root(e)
                    free = sorted((x for x in self.seats(e) if x not in on), key=lambda x: H("ring-tier-draw", seed, x))
                    got = sorted(free[:k]) if k is not None and len(free) >= k else []
                    self._single[("ring-tier", e)] = got
                return got
        return self._single_committee("ring", e, self.cp.ring_size)

    def node_committee(self, e: int, tier=None, part: int = 0) -> list:

        tp = self._tiers_staff()
        if tp is not None:
            if getattr(tp.P, "node_cons_by_tier", False):
                return (tp.committee(self.roster, f"node:{tier}:{part}", e) or []) if tier is not None else []
            return tp.committee(self.roster, "node", e) or []
        if self.cp.node_size is None:
            return self.seats(e)
        return self._single_committee("node", e, self.cp.node_size)

    def _single_committee(self, name: str, e: int, size) -> list:
        with self.lock:
            got = self._single.get((name, e))
            if got is not None:
                return got
            p = self.period(e)
            k = size if size is not None else self.layout(p)["k"]
            seats = self.seats(e)
            e0 = p * max(1, self.cp.redraw_every)
            if k is None:
                got = []
            elif e == e0:
                seed = self.prev_root(e)
                got = sorted(sorted(seats, key=lambda s: H(name + "-draw", seed, s))[:k])
            else:
                prev = self._single_committee(name, e - 1, size)
                live, seed = set(seats), self.prev_root(e)
                stay = [s for s in prev if s in live]
                leave = sorted(stay, key=lambda s: H(name + "-out", seed, s))[:self.cp.replace_per_epoch]
                stay = [s for s in stay if s not in leave]
                pool = sorted((s for s in seats if s not in prev), key=lambda s: H(name + "-in", seed, s))
                got = sorted(stay + pool[:k - len(stay)])
            self._single[(name, e)] = got
            return got

    def quorum_check(self, members: list, e: int, msg: bytes, quorum: dict, least: int | None) -> str | None:

        if least is None or len(members) < least:
            return "the committee is under its safety floor"
        stake = self.roster.epoch_stake[e] if e < len(self.roster.epoch_stake) else {}
        total = sum(stake.get(s, 0) for s in members)
        got = 0
        for seat in members:
            sig = quorum.get(seat)
            if sig is None:
                continue
            vk = self.roster.key(e, seat)
            if vk is None:
                continue
            try:
                self.checks["sig_verifies"] += 1
                vk.verify(msg, bytes.fromhex(sig))
                got += stake.get(seat, 0)
            except (BadSignatureError, ValueError, TypeError):
                pass
        return None if total > 0 and 3 * got > 2 * total else "lacks two thirds of its committee's stake"

    def wire_check(self, wire: dict, quorum: dict, msg: bytes) -> str | None:

        e = wire["epoch"]
        fam, idx = self.cell_of(wire["payee"], e)
        if idx is None:
            return "wire: no cell committee can be safe at this roster size"
        members, least = self.account_committee(wire["payee"], fam, idx, e)
        why = self.quorum_check(members, e, msg, quorum, least)
        return None if why is None else f"wire: its cell's committee ({fam} {idx}) {why}"

    def _ensure_period(self, p: int):

        with self.period_lock:
            if self.period_live == p:
                return
            old, was = self.ledgers, self.period_live
            if was is not None:
                self.load_seen[was] = {f: sum(l.ops for (g, _), l in old.items() if g == f) for f in FAMILIES}
            e0 = p * max(1, self.cp.redraw_every)
            lay = self.layout(p)
            new = {(fam, i): Ledger(f"{fam}-{p}-{i}") for fam in FAMILIES for i in range(lay[fam])}
            for (fam, i), led in sorted(old.items()):
                with led.lock:
                    led.closed = True
                    for acct, rec in led.accounts.items():
                        f2, j = self.cell_of(acct, e0)
                        if j is None:
                            continue
                        dst = new[(f2, j)]
                        dst.accounts[acct] = rec
                        dst.consumed.update(rec["wires"])
                        dst.consumed.update({n: canon(r).hex() for n, r in rec.get("outs", {}).items()})
                        dst.consumed.update(rec.get("settled", {}))
                        if (fam, i) != (f2, j):
                            led.note(e0, "hand-out", acct, dst.name, count=False)
                            dst.note(e0, "hand-in", acct, led.name, count=False)
                            with self.lock:
                                self.handovers.append((p, acct, led.name, dst.name))
            self.ledgers, self.period_live = new, p

    class _Hold:
        def __init__(self, cells, accounts):
            self.cells, self.accounts, self.led = cells, accounts, None

        def __enter__(self):
            for _ in range(4):
                why, led = self.cells.wire_ledger(self.accounts)
                if why:
                    raise Refused(why)
                led.lock.acquire()
                if not led.closed:
                    self.led = led
                    return led
                led.lock.release()
            raise Refused("the cells were redrawn while this record waited; try again")

        def __exit__(self, *a):
            self.led.lock.release()
            return False

    def hold(self, accounts):

        return Cells._Hold(self, accounts)

    def ledger_of(self, account: str, e: int | None = None) -> Ledger:
        e = self.roster.current() if e is None else e
        self._ensure_period(self.period(e))
        fam, idx = self.cell_of(account, e)
        if idx is None:
            raise Refused("no cell committee can be safe at this roster size")
        return self.ledgers[(fam, idx)]

    def wire_ledger(self, accounts) -> tuple:

        accounts = sorted(set(accounts))
        if not accounts:
            return "a record names no account", None
        try:
            leds = {id(l): l for l in (self.ledger_of(a) for a in accounts)}
        except Refused as x:
            return x.why, None
        if len(leds) != 1:
            return "a record may not cross cells", None
        return None, next(iter(leds.values()))

    def take_wire(self, led: Ledger, account: str, nul: str, binding: str):

        rec = _rec(led, account)
        rec["wires"][nul] = binding
        led.consumed[nul] = binding
        led.note(self.roster.current(), "wire", account, nul, binding)

    def take_opening(self, led: Ledger, account: str, beacon: str, nul: str):
        rec = _rec(led, account)
        rec["beacon"] = beacon
        led.note(self.roster.current(), "open", account, beacon, nul)

    def _certified(self, P, cert) -> str | None:
        from . import core
        try:
            cert = core.cert_copy(P, cert)
        except Refused as x:
            return x.why
        why = core.cert_valid(P, self.roster, cert) or core.acceptance_ok(P, self.roster, cert, check_wires=False)
        return None if why is None else "not a certified, accepted transition: " + why

    def record_out(self, P, cert, out_index: int, rail: str, dest: str, quorum: dict) -> str | None:

        why = self._certified(P, cert)
        if why:
            return why
        if getattr(P, "evidence_lock", False):
            from . import core
            ne = cert.body["new_head"].get("epoch")
            if not isinstance(ne, int) or not self.roster.current() > ne + core.evidence_epochs(P):
                return "evidence lock: money out waits until the payment's evidence period has ended"
        outs = cert.body.get("outputs") or []
        if not isinstance(out_index, int) or not 0 <= out_index < len(outs):
            return "no such output"
        o = outs[out_index]
        if o.get("payee") != EXIT:
            return "the output is not addressed to the exit"
        if not isinstance(o.get("amount"), int):
            return "money out needs an open amount (hidden amounts: OPEN)"
        acct = cert.body["old_head"]["account"]
        e = self.roster.current()
        rec = {"kind": "out", "account": acct, "cert": cert.digest().hex(), "out": out_index, "amount": o["amount"],
               "rail": rail, "dest": dest, "epoch": e}
        name = H("cell-out", cert.digest(), out_index).hex()
        try:
            with self.hold([acct]) as led:
                prior = _rec(led, acct)["outs"].get(name)
                if prior is not None or name in led.consumed:
                    same = prior is not None and {k: v for k, v in prior.items() if k != "epoch"} == \
                        {k: v for k, v in rec.items() if k != "epoch"}
                    return None if same else "this output has already left the system under another record"
                fam, idx = self.cell_of(acct, e)
                members, least = self.account_committee(acct, fam, idx, e)
                why = self.quorum_check(members, e, out_msg(rec), quorum, least)
                if why:
                    return f"money out: its cell's committee ({fam} {idx}) {why}"
                if getattr(P, "pool_outflow", False):
                    from . import outflow
                    why = outflow.out_of(P, self.roster, cert, out_index)
                    if why:
                        return why
                _rec(led, acct)["outs"][name] = rec
                led.consumed[name] = canon(rec).hex()
                led.note(e, "out", acct, name, canon(rec).hex())
                return None
        except Refused as x:
            return x.why

    def settle_wire(self, P, cert, quorum: dict) -> str | None:

        acct = cert.body["old_head"]["account"]
        if self.family_of(acct) != "wire":
            return "not a wire account"
        why = self._certified(P, cert)
        if why:
            return why
        e = self.roster.current()
        slot = cert.body["old_head"]["index"]
        name = H("cell-settle", acct, slot).hex()
        dg = cert.digest().hex()
        try:
            with self.hold([acct]) as led:
                prior = led.consumed.get(name)
                if prior is not None:
                    return None if prior == dg else "this wire's slot is already settled with another payment"
                fam, idx = self.cell_of(acct, e)
                members, least = self.account_committee(acct, fam, idx, e)
                why = self.quorum_check(members, e, settle_msg(acct, slot, dg), quorum, least)
                if why:
                    return f"wire: its cell's committee ({fam} {idx}) {why}"
                _rec(led, acct)["settled"][name] = dg
                led.consumed[name] = dg
                led.note(e, "settle", acct, slot, dg)
                return None
        except Refused as x:
            return x.why

    def seal(self, e: int) -> str:

        with self.lock:
            if e in self.epoch_record:
                return self.epoch_record[e]
            roots = sorted((led.name, led.root(e)) for led in self.ledgers.values())
            roots.append(("ring", self.ring_ledger.root(e)))
            r = H("epoch-record", e, self.roster.digest(e), canon(roots)).hex()
            self.epoch_record[e] = r
            return r

EXIT = "exit"

def _rec(led: Ledger, account: str) -> dict:
    return led.accounts.setdefault(account, {"wires": {}, "beacon": None, "outs": {}, "settled": {}})

def out_msg(rec: dict) -> bytes:
    return H("cell-out-record", canon(rec))

def settle_msg(account: str, slot: int, cert_digest_hex: str) -> bytes:
    return H("cell-settle", account, slot, cert_digest_hex)

def change_msg(epoch: int, changes: list, tier=None, part: int = 0) -> bytes:
    if tier is not None:
        return H("node-change-tier", epoch, tier, part, canon(changes))
    return H("node-change", epoch, canon(changes))

def apply_changes(cells: Cells, changes: list, quorum: dict, bls_keys: dict, tier=None, part: int = 0,
                  **new_epoch_args) -> int:

    R = cells.roster
    e = R.current()
    tp = cells._tiers_staff()
    by_tier = tp is not None and getattr(tp.P, "node_cons_by_tier", False)
    if by_tier and tier is None:
        raise Refused("node committee: name the tier whose nodes this changes")
    if not by_tier:
        tier = None
    if not by_tier:
        part = 0
    members = cells.node_committee(e, tier, part)
    why = cells.quorum_check(members, e, change_msg(e, changes, tier, part), quorum, 1)
    if why:
        raise Refused("node committee: " + why)
    seats = dict(R.epochs[e])
    stake = dict(R.stake)
    for ch in changes:
        if not isinstance(ch, list) or not ch:
            raise Refused("node committee: malformed change")
        if by_tier:

            if ch[0] == "admit" and len(ch) == 4:
                t_new = tp.tier_of_stake(int(ch[3]))
                if t_new != tier:
                    raise Refused(f"node committee: tier {tier} admits only its own tier's nodes (stake is {t_new})")
                if tp.node_part(ch[2]) != part:
                    raise Refused(f"node committee: that node answers to part {tp.node_part(ch[2])}, not {part}")
            elif ch[0] in ("remove", "stake") and len(ch) >= 2:
                if tp.seat_tier(R, e, ch[1]) != tier:
                    raise Refused(f"node committee: seat is not of tier {tier}")
                if tp.node_part(R.epochs[e].get(ch[1])) != part:
                    raise Refused(f"node committee: seat answers to another part than {part}")
                if ch[0] == "stake" and len(ch) == 3 and tp.tier_of_stake(int(ch[2])) != tier:
                    raise Refused("node committee: a restake that leaves the tier (moves between tiers: OPEN)")
        if ch[0] == "admit" and len(ch) == 4:
            _, s, vk, amt = ch
            if s in seats or s in R.tombstoned:
                raise Refused("node committee: that seat cannot be admitted")
            seats[s], stake[s] = vk, int(amt)
        elif ch[0] == "remove" and len(ch) == 2:
            seats.pop(ch[1], None)
        elif ch[0] == "stake" and len(ch) == 3 and ch[1] in seats and int(ch[2]) >= 0:
            stake[ch[1]] = int(ch[2])
        else:
            raise Refused("node committee: malformed change")
    R.stake.update(stake)
    return R.new_epoch(seats, {s: v for s, v in bls_keys.items() if s in seats}, **new_epoch_args)

def sizing(N: int, rotten: float, fail_odds: float) -> dict:

    k = safety_floor(N, rotten, fail_odds)
    if k is None:
        return {"N": N, "rotten": rotten, "fail_odds": fail_odds, "k": None}
    q = (2 * k) // 3 + 1
    return {"N": N, "rotten": rotten, "fail_odds": fail_odds, "k": k, "quorum": q, "cells_most": N // k,

            "messages_per_record": 2 * k, "verifies_per_check": q}
