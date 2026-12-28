from dataclasses import dataclass

from .core import H, Refused, stake_share

@dataclass(frozen=True)
class Level:
    name: str
    min_stake: int
    cap: int

def lab_levels(P, caps=(("coin", 300_000_000), ("banknote", 3_000_000_000), ("wire", 30_000_000_000))) -> list:
    k = stake_share(P)
    return [Level(n, int(-(-c * k // 1)) + 1, c) for n, c in caps]

class TierPools:
    def __init__(self, P, levels, pool_size=None, committee_size=None, staff_committees=True, default_tier=None):
        levels = sorted(levels, key=lambda lv: lv.min_stake)

        self.drop_tombstoned = bool(getattr(P, "fixes", {}).get("tombstone", True))
        names = [lv.name for lv in levels]
        if not levels or len(set(names)) != len(names):
            raise ValueError("tier_pools: one or more levels, each with its own name")
        k = stake_share(P)
        for lv in levels:
            if type(lv.min_stake) is not int or type(lv.cap) is not int or lv.min_stake <= 0 or lv.cap <= 0:
                raise ValueError("tier_pools: stakes and caps are positive whole micro-dollars")
            if lv.min_stake < k * lv.cap:
                raise ValueError(f"tier_pools: level {lv.name} stake {lv.min_stake} does not cover its cap "
                                 f"{lv.cap} (needs {k * lv.cap:.0f} at stake_share {k:.5f})")
        self.P, self.levels = P, levels
        self.pool_size = pool_size if pool_size is not None else P.m + P.v
        if self.pool_size < P.m + P.v:
            raise ValueError(f"tier_pools: a pool needs at least m + v = {P.m + P.v} seats")

        if isinstance(committee_size, dict):
            bad = [n for n, k in committee_size.items()
                   if n != "node" and n not in names and not (n.startswith("node:") and n.split(":")[1] in names)
                   or type(k) is not int or k < 1]
            if bad:
                raise ValueError(f"tier_pools: committee sizes are whole numbers for 'node' or a level: {bad}")
        self.committee_size = committee_size
        self.staff_committees = staff_committees
        self.default_tier = default_tier or levels[0].name
        if self.default_tier not in names:
            raise ValueError("tier_pools: no such default tier")
        self.account_tier: dict = {}
        self._layout: dict = {}
        self._committees: dict = {}
        self.counts = {"picks": 0}
        self.cover = None
        self.adapter = None
        self.sizer = None

    def attach(self, roster):
        roster.tier_pools = self
        return self

    def open_in(self, account: str, tier: str):

        if tier not in {lv.name for lv in self.levels}:
            raise Refused("no such tier")
        was = self.account_tier.get(account)
        if was is not None and was != tier:
            raise Refused("an account's tier is fixed at its opening")
        self.account_tier[account] = tier

    def tier_of_account(self, account: str) -> str:
        return self.account_tier.get(account, self.default_tier)

    def level(self, name: str) -> Level:
        return next(lv for lv in self.levels if lv.name == name)

    @staticmethod
    def _stake(roster, e: int, s: str) -> int:
        es = roster.epoch_stake[e] if e < len(roster.epoch_stake) else None
        return (es if es is not None else roster.stake).get(s, 0)

    def tier_of_seat(self, roster, e: int, s: str):
        st, got = self._stake(roster, e, s), None
        ad = self.adapter if getattr(self.P, "stake_adapt", False) else None
        th = ad.thresholds(roster, e) if ad is not None else None
        if getattr(self.P, "stake_epoch_cover", False):
            from . import epochcover
            th = epochcover.get(self).thresholds(roster, e, th or {lv.name: lv.min_stake for lv in self.levels})
        for lv in self.levels:
            if st >= (lv.min_stake if th is None else th[lv.name]):
                got = lv.name
        return got

    @staticmethod
    def _lot(roster, s: str):
        return roster.seat_lot.get(s, s)

    def layout(self, roster, e: int, lot_before=None) -> dict:

        got = self._layout.get(e if lot_before is None else (e, lot_before))
        if got is not None:
            return got
        if lot_before is not None and all(roster.lot_epoch.get(s, lot_before + 1) <= lot_before
                                          for s in roster.epochs[e]):
            got = self._layout[(e, lot_before)] = self.layout(roster, e)
            return got
        dig = roster.digest(e)
        by_tier = {lv.name: [] for lv in self.levels}
        for s in roster.epochs[e]:
            if self.drop_tombstoned and s in roster.tombstoned:
                continue
            if lot_before is not None and roster.lot_epoch.get(s, lot_before + 1) > lot_before:
                continue
            t = self.tier_of_seat(roster, e, s)
            if t is not None:
                by_tier[t].append(s)
        own = {t: list(ss) for t, ss in by_tier.items()}
        if getattr(self.P, "tier_nested", False):

            names = [lv.name for lv in self.levels]
            for i, t in enumerate(names):
                by_tier[t] = [s for u in names[i:] for s in own[u]]
        pools, seat, member = {}, {}, {}
        for t, ss in by_tier.items():
            ranked = sorted(ss, key=lambda s: H("tier-pool", dig, t, self._lot(roster, s)))
            n = len(ranked) // self.pool_size
            pools[t] = [frozenset(ranked[i::n]) for i in range(n)] if n else []
            for i, p in enumerate(pools[t]):
                for s in p:
                    member.setdefault(s, {})[t] = i
        for t, ss in own.items():
            for s in ss:
                if t in member.get(s, {}):
                    seat[s] = (t, member[s][t])
        got = self._layout[e if lot_before is None else (e, lot_before)] = {"pools": pools, "seat": seat,
                                                                            "member": member}
        return got

    def pool_for(self, P, roster, head: dict, e: int, seed: bytes, lot_before=None) -> tuple:

        t = self.tier_of_account(head["account"])
        bal = head.get("balance")
        if type(bal) is int and bal > self.level(t).cap:
            raise Refused(f"tier_pools: the head holds more than tier {t} is staked for")
        pools = self.layout(roster, e, lot_before)["pools"][t]
        if not pools:
            raise Refused(f"tier_pools: tier {t} has no pool of {self.pool_size} seats in epoch {e}")
        i = int.from_bytes(H("tier-pool-pick", seed)[:8], "big") % len(pools)
        self.counts["picks"] += 1
        return t, i, pools[i]

    def committees(self, roster, e: int) -> dict:

        got = self._committees.get(e)
        if got is not None:
            return got
        lay, dig = self.layout(roster, e), roster.digest(e)
        seats_of = {lv.name: sorted(s for s, (t, _) in lay["seat"].items() if t == lv.name) for lv in self.levels}
        taken, got = set(), {}
        top = next((lv.name for lv in reversed(self.levels) if seats_of[lv.name]), None)

        def draw(name, ss):
            size = self.size_of(name, e)
            if not size:
                return []
            free = [s for s in ss if s not in taken]
            if size != self.size_of_base(name):
                size = self.sizer.cut(name, size, len(free), self.size_of_base(name))
            rank = lambda s: H("tier-committee", dig, name, self._lot(roster, s))
            picked = sorted(free, key=rank)[:size]
            if len(picked) < size and getattr(self.P, "committee_share_small", False):

                again = sorted((s for s in ss if s in taken), key=rank)[:size - len(picked)]
                picked += again
                self.counts["shared"] = self.counts.get("shared", 0) + len(again)
            picked = sorted(picked)
            taken.update(picked)
            return picked
        if getattr(self.P, "node_cons_by_tier", False):

            parts = getattr(self.P, "tally_consensuses", 1)
            for lv in reversed(self.levels):
                for i in range(parts):
                    nm = f"node:{lv.name}:{i}"
                    got[nm] = draw(nm, seats_of[lv.name])
                got["account:" + lv.name] = draw("account:" + lv.name, seats_of[lv.name])
        else:
            got["node"] = draw("node", seats_of[top]) if top is not None else []
            for lv in reversed(self.levels):
                got["account:" + lv.name] = draw("account:" + lv.name, seats_of[lv.name])
        self._committees[e] = got
        return got

    def size_of(self, name: str, e: "int | None" = None):

        if e is not None and self.sizer is not None and name.startswith("account:") \
                and getattr(self.P, "committee_by_money", False):
            got = self.sizer.size(name, e)
            if got is not None:
                return got
        return self.size_of_base(name)

    def size_of_base(self, name: str):

        cs = self.committee_size
        if isinstance(cs, dict):
            if name.startswith("node:"):
                tier = name.split(":")[1]
                return cs.get(name, cs.get("node:" + tier, cs.get("node")))
            return cs.get(name.split(":", 1)[-1] if name != "node" else "node")
        return cs

    def node_part(self, key) -> int:

        return int.from_bytes(H("nodeconsensus", key)[:8], "big") % getattr(self.P, "tally_consensuses", 1)

    def tier_of_stake(self, amount: int):

        got = None
        for lv in self.levels:
            if amount >= lv.min_stake:
                got = lv.name
        return got

    def seat_tier(self, roster, e: int, s: str):

        got = self.layout(roster, e)["seat"].get(s)
        return got[0] if got is not None else None

    def committee(self, roster, name: str, e: int):

        c = self.committees(roster, e).get(name)
        k = self.size_of(name)
        return c if c is not None and k and len(c) >= k else None

LAB_DEFAULT_TIER = "banknote"
LAB_COMMITTEE = 40

def lab_tier_levels(lab, levels=None, default_tier=LAB_DEFAULT_TIER, fit=False, pool_size=None) -> list:

    P, r = lab.P, lab.roster
    levels = list(levels) if levels is not None else lab_levels(P)
    levels = sorted(levels, key=lambda lv: lv.min_stake)
    if fit:
        need = pool_size if pool_size is not None else P.m + P.v
        order = [lv for lv in levels if lv.name == default_tier] + [lv for lv in levels if lv.name != default_tier]
        k = max(1, min(len(order), len(lab.checkers) // need))
        levels = sorted(order[:k], key=lambda lv: lv.min_stake)
    for i, c in enumerate(lab.checkers):
        lv = levels[i % len(levels)]
        r.stake[c.seat] = -(-lv.min_stake // 1_000_000) * 1_000_000
    return levels

def lab_tiers(lab, levels=None, default_tier=LAB_DEFAULT_TIER, committee_size=LAB_COMMITTEE, fit=False,
              pool_size=None):

    P, r = lab.P, lab.roster
    levels = lab_tier_levels(lab, levels, default_tier, fit, pool_size)
    r.new_epoch({c.seat: c.vk for c in lab.checkers}, {c.seat: (c.bpk, c.bpop) for c in lab.checkers},
                P.fixes["proof_of_possession"], P.fixes["tombstone"], P.fixes["bls_key_unique"],
                P.fixes["sign_key_unique"])
    return TierPools(P, levels, pool_size=pool_size, committee_size=committee_size,
                     default_tier=default_tier).attach(r)
