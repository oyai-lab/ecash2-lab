from . import compact, zk
from .exchange import CURRENCIES, fine_on

BITS = 63

def _ctx(c: str, bidder, sell: int, B) -> bytes:
    return b"".join((b"ecash2-prefund-v1|", c.encode(), b"|", repr(bidder).encode(), b"|", bytes([sell]),
                     zk.pt_bytes(B)))

def _dctx(ref: bytes, bidder, cur: int) -> bytes:
    return b"".join((b"ecash2-prefund-deposit-v1|", bytes(ref), b"|", repr(bidder).encode(), b"|", bytes([cur])))

class HiddenFunds:

    def __init__(self, balances: dict, penalty: float = 0.01, net_release: bool = False, min_fine: int = 0):
        self.penalty = penalty
        self.net_release, self.min_fine = net_release, min_fine

        ncur = len(next(iter(balances.values()))) if balances else len(CURRENCIES)
        self.burned = [0] * ncur
        self.bal = {k: list(v) for k, v in balances.items()}
        self._r = {k: [zk.rand_scalar() for _ in v] for k, v in balances.items()}
        self.ledger = {k: [zk.commit(v, r)[0] for v, r in zip(vals, self._r[k])]
                       for k, vals in balances.items()}
        self.locks = {}
        self.proofs = {}
        self.held = {}
        self._open = {}

    def prove_lock(self, c: str, bidder, sell: int, amount: int):

        if bidder not in self.bal or type(amount) is not int or not 0 < amount <= self.bal[bidder][sell]:
            raise ValueError("bad bid: not funded")
        b, r = self.bal[bidder][sell], self._r[bidder][sell]
        L, s = zk.commit(amount)
        B = self.ledger[bidder][sell]
        proof = compact.prove(_ctx(c, bidder, sell, B), [amount, b - amount], [s, r - s], [BITS, BITS])
        return L, s, proof

    def accept_lock(self, c: str, bidder, sell: int, L, proof: bytes) -> None:

        if c in self.locks or c in self.held:
            raise ValueError("bad bid: lock already taken")
        B = self.ledger.get(bidder, [None] * (sell + 1))[sell]
        if B is None or not isinstance(proof, bytes) or \
                not compact.verify(_ctx(c, bidder, sell, B), [L, B - L], [BITS, BITS], proof):
            raise ValueError("bad bid: no proof the money is there")
        self.ledger[bidder][sell] = B - L
        self.locks[c] = (bidder, sell, L)
        self.proofs[c] = proof

    def lock(self, c, bidder, sell, amount):

        L, s, proof = self.prove_lock(c, bidder, sell, amount)
        self.accept_lock(c, bidder, sell, L, proof)
        self.bal[bidder][sell] -= amount
        self._r[bidder][sell] = self._r[bidder][sell] - s
        self._open[c] = (amount, s)

    def matches(self, c, opening) -> bool:

        x, w = self.locks.get(c), self._open.get(c)
        if x is None or w is None or (opening[0], opening[1]) != (x[0], x[1]) or opening[3] != w[0]:
            return False
        return zk.commit(w[0], w[1])[0] == x[2]

    def unopened(self, opened: set) -> list:

        out = []
        for c in [c for c in self.locks if c not in opened]:
            self.held[c] = self.locks.pop(c)
            out.append(c)
        return out

    def open_late(self, c, amount: int, s) -> int:

        b, sell, L = self.held[c]
        if type(amount) is not int or zk.commit(amount, s)[0] != L:
            raise ValueError("late opening does not open the lock")
        fine = fine_on(amount, self.penalty, self.min_fine)
        del self.held[c]
        self.burned[sell] += fine
        back, bs = zk.commit(amount - fine, s)
        self.ledger[b][sell] = self.ledger[b][sell] + back
        self.bal[b][sell] += amount - fine
        self._r[b][sell] = self._r[b][sell] + s
        self._open.pop(c, None)
        return fine

    def settle_lock(self, c, sold: int, buy: int, bought: int):

        b, sell, L = self.locks[c]
        amount, s = self._open[c]
        if type(sold) is not int or type(bought) is not int or not 0 <= sold <= amount or bought < 0:
            raise ValueError("settle_lock: sold must lie within the lock and bought be at least 0")
        del self.locks[c], self._open[c]
        self.ledger[b][sell] = self.ledger[b][sell] + L - zk.commit(sold, zk.ZERO)[0]
        if bought:
            self.ledger[b][buy] = self.ledger[b][buy] + zk.commit(bought, zk.ZERO)[0]
        self.bal[b][sell] += amount - sold
        self.bal[b][buy] += bought
        self._r[b][sell] = self._r[b][sell] + s

    def release(self, c):
        if self.net_release:
            raise ValueError("net_release: a lock is released by settle_lock, net of what its bid sold (model 50)")
        b, sell, L = self.locks.pop(c)
        amount, s = self._open.pop(c)
        self.ledger[b][sell] = self.ledger[b][sell] + L
        self.bal[b][sell] += amount
        self._r[b][sell] = self._r[b][sell] + s

    def deposit(self, ref: bytes, bidder, cur: int, amount: int):

        if type(amount) is not int or amount <= 0 or not isinstance(ref, (bytes, bytearray)):
            raise ValueError("bad deposit")
        D, r = zk.commit(amount)
        proof = zk.balance_prove(_dctx(ref, bidder, cur), [D], [], amount, [r], [])
        return D, r, proof

    def accept_deposit(self, ref: bytes, bidder, cur: int, amount: int, D, proof: bytes) -> None:

        refs = self.__dict__.setdefault("refs", set())
        if bytes(ref) in refs:
            raise ValueError("bad deposit: this credit already funded a deposit")
        if not zk.balance_verify(_dctx(ref, bidder, cur), [D], [], amount, proof):
            raise ValueError("bad deposit: the commitment does not hold the credit's amount")
        refs.add(bytes(ref))
        n = len(self.burned)
        if bidder not in self.ledger:
            self.ledger[bidder] = [zk.commit(0, zk.ZERO)[0] for _ in range(n)]
        self.ledger[bidder][cur] = self.ledger[bidder][cur] + D

    def fund(self, ref: bytes, bidder, cur: int, amount: int) -> None:

        D, r, proof = self.deposit(ref, bidder, cur, amount)
        self.accept_deposit(ref, bidder, cur, amount, D, proof)
        n = len(self.burned)
        self.bal.setdefault(bidder, [0] * n)[cur] += amount
        rr = self._r.setdefault(bidder, [zk.ZERO] * n)
        rr[cur] = rr[cur] + r

    def pay_out(self, bidder, cur: int, amount: int) -> None:

        if type(amount) is not int or amount < 0 or bidder not in self.bal or self.bal[bidder][cur] < amount:
            raise ValueError("bad payout")
        self.ledger[bidder][cur] = self.ledger[bidder][cur] - zk.commit(amount, zk.ZERO)[0]
        self.bal[bidder][cur] -= amount
        if not any(self.bal[bidder]) and not any(c[1] == bidder for c in list(self.locks.values()) +
                                                 list(self.held.values())):
            del self.bal[bidder], self._r[bidder], self.ledger[bidder]

    def ledger_opens(self, bidder) -> bool:

        return all(zk.commit(v, r)[0] == B for v, r, B in zip(self.bal[bidder], self._r[bidder], self.ledger[bidder]))
