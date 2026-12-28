import math

POLICIES = {}

def need(m: int) -> int:

    return (2 * m) // 3 + 1

def tail(m: int, p: float, k: int) -> float:

    if k <= 0:
        return 1.0
    if k > m or p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 1.0
    lp, lq, lm = math.log(p), math.log1p(-p), math.lgamma(m + 1)
    terms = [lm - math.lgamma(i + 1) - math.lgamma(m - i + 1) + i * lp + (m - i) * lq for i in range(k, m + 1)]
    top = max(terms)
    return math.exp(top) * sum(math.exp(t - top) for t in terms)

def capture(m: int, P) -> float:

    return tail(m, float(getattr(P, "committee_coalition", 1 / 3)), need(m))

def register(name: str, fn):

    POLICIES[name] = fn

def _loss(held: int, base: int, P) -> int:
    budget = int(getattr(P, "committee_loss_budget", 1_000_000))
    hi = int(getattr(P, "committee_size_max", 512))
    m = max(1, base)
    while m < hi and held * capture(m, P) > budget:
        m += 1
    return m

register("loss", _loss)

def size_for(policy: str, held: int, base: int, P) -> int:
    fn = POLICIES.get(policy)
    if fn is None:
        raise ValueError(f"committee_by_money: no policy {policy!r} (register one)")
    hi = int(getattr(P, "committee_size_max", 512))
    return max(base, min(hi, int(fn(held, base, P))))

class Sizer:

    def __init__(self, P, tp):
        self.P, self.tp = P, tp
        self.held = {lv.name: 0 for lv in tp.levels}
        self.sizes: dict = {}
        self.counts = {"wires": 0, "cut": 0}

    def attach(self):
        self.tp.sizer = self
        return self

    def take_wire(self, w: dict, out: bool = False):

        t = self.tp.tier_of_account(w["payee"])
        if t in self.held:
            self.held[t] += -int(w["amount"]) if out else int(w["amount"])
            self.held[t] = max(0, self.held[t])
            self.counts["wires"] += 1

    def base(self, tier: str):

        return self.tp.size_of_base("account:" + tier)

    def size(self, name: str, e: int):
        got = self.sizes.get(e)
        return None if got is None else got.get(name)

    def set_next(self, roster, e: int) -> dict:

        P, pol = self.P, getattr(self.P, "committee_policy", "loss")
        out, nxt = {}, {}
        for lv in self.tp.levels:
            b = self.base(lv.name)
            if not b:
                continue
            want = size_for(pol, self.held[lv.name], b, P)
            nxt["account:" + lv.name] = want
            out[lv.name] = {"held": self.held[lv.name], "base": b, "size": want, "chance": capture(want, P)}
        self.sizes[e + 1] = nxt
        return out

    def cut(self, name: str, want: int, free: int, base: int) -> int:

        if want <= free:
            return want
        self.counts["cut"] += 1
        return max(base, free)
