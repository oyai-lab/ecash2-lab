import math

from .core import stake_share

LOG_EPS = 1e-300

def _logpmf(n: int, p: float, k: int) -> float:
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
            + k * math.log(p) + (n - k) * math.log1p(-p))

def tail_bound(n: int, p: float, eps: float) -> int:

    if n <= 0 or p <= 0.0:
        return 0
    if p >= 1.0:
        return n
    mu, sd = n * p, math.sqrt(n * p * (1 - p))
    lo = max(0, int(mu))
    hi = min(n, int(mu + 60 * sd + 60))
    tail, k = 0.0, hi
    while k > lo:
        t = tail + math.exp(_logpmf(n, p, k))
        if t > eps:
            return k
        tail, k = t, k - 1
    return lo

def rate_of(P, tier: str) -> float:
    for name, r in getattr(P, "cover_rates", ()) or ():
        if name == tier:
            return float(r)
    raise ValueError(f"stake_epoch_cover: no rate for tier {tier} in cover_rates")

def juries_bound(P, tier: str, pool_size: int) -> int:

    pays = int(math.ceil(rate_of(P, tier) * float(P.epoch_seconds)))
    return tail_bound(pays, min(1.0, P.m / float(pool_size)), float(getattr(P, "cover_tail", 1e-9)))

def cover_need(P, levels, pool_size: int) -> dict:

    k, out, acc = stake_share(P), {}, 0
    nested = bool(getattr(P, "tier_nested", False))
    for lv in sorted(levels, key=lambda x: x.min_stake):
        own = lv.cap * juries_bound(P, lv.name, pool_size)
        acc = acc + own if nested else own
        out[lv.name] = int(math.ceil(k * acc))
    return out

class EpochCover:

    def __init__(self, P, tiers):
        self.P, self.tiers = P, tiers
        self.need = cover_need(P, tiers.levels, tiers.pool_size)
        self._th, self.kept = {}, []

    def attach(self):
        self.tiers.cover = self
        return self

    def thresholds(self, roster, e: int, base: dict) -> dict:

        got = self._th.get(e)
        if got is not None:
            return got
        th, low = {}, -1
        for lv in self.tiers.levels:
            th[lv.name] = max(base[lv.name], self.need[lv.name], low + 1)
            low = th[lv.name]
        if getattr(self.P, "stake_keep_pool", True):
            es = roster.epoch_stake[e] if e < len(roster.epoch_stake) and roster.epoch_stake[e] is not None \
                else roster.stake
            st = [es.get(s, 0) for s in roster.epochs[e]]
            k, up = self.tiers.pool_size, float("inf")
            for lv in reversed(self.tiers.levels):
                t, fl = lv.name, base[lv.name]
                if th[t] > fl and sum(1 for x in st if th[t] <= x < up) < k:
                    cand = sorted((x for x in st if fl <= x < up), reverse=True)
                    held = max(fl, cand[k - 1] if len(cand) >= k else fl)
                    if held < th[t]:
                        self.kept.append({"epoch": e, "tier": t, "cover": th[t], "to": held})
                        th[t] = held
                up = th[t]
        self._th[e] = th
        return th

def get(tiers):

    c = getattr(tiers, "cover", None)
    return c if c is not None else EpochCover(tiers.P, tiers).attach()

def restake_lab(lab):

    tp = lab.roster.tier_pools
    ec = get(tp)
    want, low = {}, -1
    for lv in tp.levels:
        low = want[lv.name] = max(lv.min_stake, ec.need[lv.name], low + 1)
    for c in lab.checkers:
        t = tp.tier_of_stake(lab.roster.stake.get(c.seat, 0))
        if t is not None:
            lab.roster.stake[c.seat] = want[t]
    P, r = lab.P, lab.roster
    r.new_epoch({c.seat: c.vk for c in lab.checkers}, {c.seat: (c.bpk, c.bpop) for c in lab.checkers},
                P.fixes["proof_of_possession"], P.fixes["tombstone"], P.fixes["bls_key_unique"],
                P.fixes["sign_key_unique"])
    return want
