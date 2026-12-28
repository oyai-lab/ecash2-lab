import math

from .core import Refused

POLICIES = {}

def register(name: str, fn):

    POLICIES[name] = fn
    return fn

def _half(minimum: int, busiest: float, floor: int, P) -> int:

    target = float(getattr(P, "stake_adapt_target", 0.5))
    up = float(getattr(P, "stake_adapt_up", 0.5))
    down = float(getattr(P, "stake_adapt_down", 0.1))
    want = minimum * (busiest / target)
    want = min(want, minimum * (1 + up))
    want = max(want, minimum * (1 - down))
    want = max(want, floor)
    return int(math.ceil(want))

register("half", _half)

def next_min(policy: str, minimum: int, busiest: float, floor: int, P) -> int:
    fn = POLICIES.get(policy)
    if fn is None:
        raise ValueError(f"stake_adapt: no policy named {policy}")
    got = int(fn(minimum, busiest, floor, P))
    return max(got, floor)

def busiest(uses: list, tier_size: int, rank: str = "third") -> float:

    if not uses:
        return 0.0
    s = sorted(uses, reverse=True)
    if rank == "max":
        return s[0]
    f = (tier_size - 1) // 3
    return s[min(f, len(s) - 1)]

def quorum(tier_size: int) -> int:

    return -(-2 * tier_size // 3)

def report_use(P, checker) -> float:

    st = checker.roster.stake.get(checker.seat, 0)
    if st <= 0:
        return 0.0
    step = float(getattr(P, "stake_report_step", 0.05))
    x = checker.exposure() / st
    return round(math.ceil(x / step - 1e-9) * step, 9) if step > 0 else x

def wire_uses(roster, records: list, e: int, seats) -> dict:

    from . import wirejury
    cfg = getattr(roster, "wire_jury", None) or {"m": 256}
    load, seen = {s: 0 for s in seats}, set()
    for r in records:
        w = r.get("wire") or {}
        if w.get("epoch") != e:
            continue
        k = (w.get("rail"), w.get("ext_id"))
        if k in seen:
            continue
        seen.add(k)
        c = wirejury.counted(cfg, int(w.get("amount", 0)))
        for s in r.get("quorum", {}):
            if s in load:
                load[s] += c
    return {s: (v / roster.stake[s] if roster.stake.get(s, 0) > 0 else 0.0) for s, v in load.items()}

class Adapter:

    def __init__(self, P, tiers):
        self.P = P
        self.tiers = tiers
        self.floor = {lv.name: lv.min_stake for lv in tiers.levels}
        self.mins = {}
        self.log = []
        self.wire_tier = (getattr(P, "wire_tier", "") or "wire")
        self.reports = {}
        self._th, self.kept = {}, []

    def attach(self):
        self.tiers.adapter = self
        return self

    def minimum(self, e: int, tier: str) -> int:

        best = None
        for ee in self.mins:
            if ee <= e and (best is None or ee > best):
                best = ee
        return self.mins[best][tier] if best is not None else self.floor[tier]

    def binding(self, e: int, tier: str) -> int:

        k = int(getattr(self.P, "stake_topup_epochs", 3))
        return min(self.minimum(x, tier) for x in range(max(0, e - k), e + 1))

    def thresholds(self, roster, e: int) -> dict:

        got = self._th.get(e)
        if got is not None:
            return got
        th = {lv.name: self.binding(e, lv.name) for lv in self.tiers.levels}
        if getattr(self.P, "stake_keep_pool", True):
            es = roster.epoch_stake[e] if e < len(roster.epoch_stake) and roster.epoch_stake[e] is not None \
                else roster.stake
            st = [es.get(s, 0) for s in roster.epochs[e]]
            k = self.tiers.pool_size
            up = float("inf")
            for lv in reversed(self.tiers.levels):
                t, fl = lv.name, self.floor[lv.name]
                if th[t] > fl and sum(1 for x in st if th[t] <= x < up) < k:
                    cand = sorted((x for x in st if fl <= x < up), reverse=True)
                    low = cand[k - 1] if len(cand) >= k else fl
                    if low < th[t]:
                        th[t] = max(fl, low)
                        self.kept.append({"epoch": e, "tier": t, "to": th[t]})
                up = th[t]
        self._th[e] = th
        return th

    def take_report(self, rep: dict):

        if not isinstance(rep, dict) or type(rep.get("epoch")) is not int or not isinstance(rep.get("node"), str):
            raise Refused("stake_adapt: a report names its node and epoch")
        u = rep.get("use")
        if not isinstance(u, (int, float)) or u < 0 or u != u:
            raise Refused("stake_adapt: a report's use is a share of stake, 0 or more")
        box = self.reports.setdefault(rep["epoch"], {})
        if rep["node"] in box:
            return False
        box[rep["node"]] = float(u)
        return True

    def adapt(self, roster, e: int, wire_records=None) -> dict:

        lay = self.tiers.layout(roster, e)
        out, policy = {}, getattr(self.P, "stake_adapt_policy", "half") or "half"
        rank = getattr(self.P, "stake_adapt_rank", "third") or "third"
        new = {}
        for lv in self.tiers.levels:
            t = lv.name
            seats = sorted(s for s, (tt, _) in lay["seat"].items() if tt == t)
            cur = self.minimum(e, t)
            if t == self.wire_tier:
                uses = wire_uses(roster, wire_records or [], e, seats)
                src = "records"
            else:
                got = self.reports.get(e, {})
                uses = {s: got[s] for s in seats if s in got}
                src = "reports"
            n, have = len(seats), len(uses)
            if n == 0 or have < quorum(n):
                nxt, why = cur, f"held: inputs from {have} of {n} nodes, under two-thirds ({quorum(n) if n else 0})"
                b = None
            else:
                b = busiest(list(uses.values()), n, rank)
                nxt = next_min(policy, cur, b, self.floor[t], self.P)
                why = f"{policy}: busiest use {b:.3f} from {have} of {n} nodes"
            lower = [new[x.name] for x in self.tiers.levels if x.min_stake < lv.min_stake and x.name in new]
            if lower and nxt < max(lower):
                nxt = max(lower)
                why += "; raised to the lower tier's minimum (order kept)"
            new[t] = nxt
            out[t] = {"epoch": e, "tier": t, "from": cur, "to": nxt, "source": src, "inputs": have, "nodes": n,
                      "busiest": b, "why": why}
            self.log.append(out[t])
        self.mins[e + 1] = new
        return out
