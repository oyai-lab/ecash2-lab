import threading

from .core import H, Refused

ALL = "all"
EXIT = "exit"

class OutflowBook:
    def __init__(self, P, roster):
        self.P, self.roster = P, roster
        self.margin = int(getattr(P, "outflow_margin", 2))
        self.lock = threading.Lock()
        self.inflow: dict = {}
        self.outflow: dict = {}
        self.let_out: dict = {}
        self.held: dict = {}
        self.counts = {"in": 0, "out": 0, "held": 0}

    def attach(self):
        self.roster.outflow = self
        return self

    def pool_of(self, account: str) -> str:
        tp = getattr(self.roster, "tier_pools", None)
        return tp.tier_of_account(account) if tp is not None else ALL

    def _stakes(self, e: int) -> dict:
        es = self.roster.epoch_stake[e] if e < len(self.roster.epoch_stake) else None
        return es if es is not None else self.roster.stake

    def seats(self, pool: str, e: int) -> list:
        st = self._stakes(e)
        if pool == ALL:
            return [s for s, v in st.items() if v > 0]
        tp = getattr(self.roster, "tier_pools", None)
        if tp is None:
            return []
        return [s for s, v in st.items() if v > 0 and tp.tier_of_seat(self.roster, e, s) == pool]

    def jury_m(self) -> int:
        jw = getattr(self.roster, "wire_jury", None)
        return int(jw["m"]) if jw else int(self.P.m)

    def at_risk(self, pool: str, e: int) -> int:
        from .wirejury import overlap
        m = self.jury_m()
        st = self._stakes(e)
        total = sum(st.get(s, 0) for s in self.seats(pool, e))
        return total * overlap(m) // m

    def limit(self, pool: str, e: int) -> int:
        return self.at_risk(pool, e) // self.margin

    def note_in(self, account: str, amount: int, e: int) -> None:
        if type(amount) is not int or amount <= 0:
            return
        with self.lock:
            k = (self.pool_of(account), e)
            self.inflow[k] = self.inflow.get(k, 0) + amount
            self.counts["in"] += 1

    def take(self, cert_digest: bytes, out_index: int, account: str, amount: int, e: int | None = None) -> str | None:

        if type(amount) is not int or amount <= 0:
            return "money out needs an open, positive amount"
        e = self.roster.current() if e is None else e
        name = H("outflow", cert_digest, out_index).hex()
        pool = self.pool_of(account)
        with self.lock:
            if name in self.let_out:
                return None
            used = self.outflow.get((pool, e), 0)
            lim = self.limit(pool, e)
            if used + amount > lim:
                self.held[name] = self.held.get(name, 0) + 1
                self.counts["held"] += 1
                return (f"held: pool {pool} has let out {used} of its bound {lim} in epoch {e} "
                        f"; this money out goes in a later epoch")
            self.outflow[(pool, e)] = used + amount
            self.let_out[name] = (pool, e, amount)
            self.counts["out"] += 1
            return None

    def report(self, e: int) -> dict:

        with self.lock:
            pools = {p for (p, x) in list(self.inflow) + list(self.outflow) if x == e}
        tp = getattr(self.roster, "tier_pools", None)
        if tp is None:
            pools.add(ALL)
        else:
            pools |= {lv.name for lv in tp.levels}
        return {p: {"in": self.inflow.get((p, e), 0), "out": self.outflow.get((p, e), 0),
                    "limit": self.limit(p, e), "at_risk": self.at_risk(p, e)} for p in sorted(pools)}

def book(roster) -> "OutflowBook | None":
    return getattr(roster, "outflow", None)

def out_of(P, roster, cert, out_index: int) -> str | None:

    b = book(roster)
    if not getattr(P, "pool_outflow", False) or b is None:
        return None
    outs = cert.body.get("outputs") or []
    if not isinstance(out_index, int) or not 0 <= out_index < len(outs):
        return "no such output"
    o = outs[out_index]
    if o.get("payee") != EXIT:
        return "the output is not addressed to the exit"
    try:
        return b.take(cert.digest(), out_index, cert.body["old_head"]["account"], o.get("amount"))
    except Refused as x:
        return x.why
