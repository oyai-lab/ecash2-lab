import threading

from .core import H, Refused

REFUND_TAG = "slash-refund"

def refund_msg(dep: dict) -> bytes:

    return H(REFUND_TAG, dep["id"], dep["seat"], dep["key"], dep["amount"], dep["payer"], dep["closed"])

class Hold:

    def __init__(self, P, roster):
        self.P, self.roster = P, roster
        self.deposits: dict[int, dict] = {}
        self.by_key: dict[tuple, int] = {}
        self.pool = 0
        self.paid: list = []
        self.lock = threading.Lock()

    def sync(self, e: int):

        r = self.roster
        seats = r.epochs[e]
        with self.lock:

            keys_of: dict[int, list] = {}
            open_of: dict[str, list] = {}
            for (ps, pk), n in self.by_key.items():
                keys_of.setdefault(n, []).append(pk)
                if self.deposits[n]["closed"] is None:
                    open_of.setdefault(ps, []).append((ps, pk))
            for s, k in seats.items():
                if (s, k) in self.by_key:
                    continue
                prior = [(ps, pk) for (ps, pk) in open_of.get(s, ()) if r.rotated.get((s, k)) == pk]
                if prior:
                    self.by_key[(s, k)] = self.by_key[prior[0]]
                    keys_of[self.by_key[prior[0]]].append(k)
                    open_of[s].append((s, k))
                    continue
                n = len(self.deposits)
                self.deposits[n] = {"id": n, "seat": s, "key": k, "amount": r.stake.get(s, 0), "payer": s,
                                    "opened": e, "closed": None, "state": "held"}
                self.by_key[(s, k)] = n
                keys_of[n] = [k]
                open_of.setdefault(s, []).append((s, k))
            for (s, k), n in list(self.by_key.items()):
                d = self.deposits[n]
                if d["closed"] is None and d["state"] == "held" and r.bond_key.get(s) not in keys_of[n]:
                    d["closed"] = e

    def _sync_quadratic(self, e: int):

        r = self.roster
        seats = r.epochs[e]
        with self.lock:
            for s, k in seats.items():
                if (s, k) in self.by_key:
                    continue
                prior = [(ps, pk) for (ps, pk), n in self.by_key.items()
                         if ps == s and self.deposits[n]["closed"] is None and r.rotated.get((s, k)) == pk]
                if prior:
                    self.by_key[(s, k)] = self.by_key[prior[0]]
                    continue
                n = len(self.deposits)
                self.deposits[n] = {"id": n, "seat": s, "key": k, "amount": r.stake.get(s, 0), "payer": s,
                                    "opened": e, "closed": None, "state": "held"}
                self.by_key[(s, k)] = n
            for (s, k), n in list(self.by_key.items()):
                d = self.deposits[n]
                if d["closed"] is None and d["state"] == "held" and r.bond_key.get(s) not in [
                        kk for (ss, kk), nn in self.by_key.items() if nn == n]:
                    d["closed"] = e

    def deposit_of(self, seat: str, key: str):
        n = self.by_key.get((seat, key))
        return None if n is None else self.deposits[n]

    def burn(self, holders: list) -> int:

        moved = 0
        with self.lock:
            for s, k in holders:
                n = self.by_key.get((s, k))
                if n is None:
                    continue
                d = self.deposits[n]
                if d["state"] != "held":
                    continue
                d["state"] = "burned"
                moved += d["amount"]
                self.pool += d["amount"]
        return moved

    def stake_total(self, e: int) -> int:
        es = self.roster.epoch_stake[e] if e < len(self.roster.epoch_stake) else {}
        return sum(es.values())

    def refund(self, n: int, recipient: str, sigs: dict) -> int:

        P, r = self.P, self.roster
        with self.lock:
            d = self.deposits.get(n)
            if d is None:
                raise Refused("no such deposit")
            if d["state"] != "held":
                raise Refused(f"deposit {n} is {d['state']}")
            if d["closed"] is None:
                raise Refused("a deposit is refunded only after its seat has left")
            now = r.current()
            if now < d["closed"] + P.unbond_epochs + P.refund_delay:
                raise Refused("the time for evidence has not passed")
            if recipient != d["payer"]:
                raise Refused("a refund goes only to the one who paid the deposit in")
            msg, es, total, got = refund_msg(d), r.epoch_stake[now], self.stake_total(now), 0
            for seat, sig in (sigs or {}).items():
                vk = r.key(now, seat)
                if vk is None or seat in r.tombstoned:
                    continue
                try:
                    vk.verify(msg, bytes.fromhex(sig))
                except Exception:
                    continue
                got += es.get(seat, 0)
            if not 3 * got > 2 * total:
                raise Refused(f"refund signed by {got} of {total} stake; more than two thirds needed")
            d["state"] = "refunded"
            self.paid.append((n, recipient, d["amount"]))
            return d["amount"]

def sign_refund(checker, hold: Hold, n: int):

    P, r = checker.P, checker.roster
    d = hold.deposits.get(n)
    if d is None or d["state"] != "held" or d["closed"] is None:
        raise Refused("nothing to refund")
    if r.current() < d["closed"] + P.unbond_epochs + P.refund_delay:
        raise Refused("the time for evidence has not passed")
    if (d["seat"], d["key"]) in getattr(checker, "cases", set()):
        raise Refused("a case is waiting against this holder")
    if checker.behavior == "silent":
        raise Refused("silent")
    return checker.key_for(r.current()).sign(refund_msg(d)).signature.hex() \
        if getattr(r, "key_rotation", False) else checker.sk.sign(refund_msg(d)).signature.hex()
