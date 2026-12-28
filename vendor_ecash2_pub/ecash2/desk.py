import threading
from dataclasses import dataclass

from . import hidden
from .core import Refused, acceptance_ok, fee_for, head_currency, signer_places, units_down
from .exchange import CURRENCIES as XCUR, Counter, default_counter

@dataclass
class Owed:

    leg_in: object
    payer: object
    sell: str
    amount: int
    payee: str
    buy: str
    out: int | None = None
    most: int = 0
    folded: object = None
    bid: tuple | None = None
    leg_out: object = None
    paid: bool = False
    why: str | None = None

class Desk:
    def __init__(self, lab, counter=None, float_minor=None, node=None):
        if counter is None:
            if getattr(lab.P, "funded_counter", False):
                kw = {}
                if getattr(lab.P, "counter_limits", False):
                    from .fxlimit import LimitBoard
                    kw["node_limits"] = LimitBoard.from_lab(lab, lab.P.counter_cap_usd, signers=lab.P.n,
                                                            jury=lab.P.m)
                if getattr(lab.P, "counter_hidden", False):
                    kw["hidden"] = True
                if getattr(lab.P, "auction_sum_clear", False):
                    kw["sum_clear"] = True
                if getattr(lab.P, "auction_round_atomic", False):
                    kw["round_atomic"] = True
                if getattr(lab.P, "auction_record_check", False):
                    kw["record_check"] = True
                if getattr(lab.P, "counter_round_only", False):
                    kw["round_only"] = True
                if getattr(lab.P, "auction_helper_settle", False):
                    kw["helper_settle"] = True
                if getattr(lab.P, "auction_helper_open", False):
                    kw["helper_open"] = True
                if getattr(lab.P, "auction_complaints", False):
                    kw["complaints"] = True
                if getattr(lab.P, "auction_key_dkg", False):
                    from .auctionkey import ThresholdAuctionKey
                    kw["key"] = ThresholdAuctionKey(7, 5, dkg=True)
                if getattr(lab.P, "auction_bind_boxes", False):
                    kw["bind_boxes"] = True
                if getattr(lab.P, "auction_cut_back", False):
                    kw["cut_back"] = True
                if getattr(lab.P, "counter_depth_limit", False):
                    from .exchange import DepthRule
                    kw["depth_follow"] = DepthRule()
                counter = default_counter(**kw)
            else:
                counter = Counter()
        self.lab, self.counter = lab, counter
        self.node = node
        fl = float_minor or {"USD": 10_000_000, "EUR": 10_000_000, "BTC": 20_000}

        self.acct = {c: lab.open_account(f"counter-{c}", fl[c], cur=c) for c in XCUR}
        self.owed = []
        self.lock = threading.RLock()

    @property
    def waiting(self):

        return [x for x in self.owed if x.out is None]

    def free(self, cur):

        return self.acct[cur].balance() - sum(x.most for x in self.owed if x.buy == cur and x.leg_out is None)

    def _out_why(self, cur, least, most):
        w, P = self.acct[cur], self.lab.P
        if least < 1:
            return "too small: it would come to nothing in the payee's currency"
        cap = hidden.in_units(hidden.PROFILES[P.profile], w.rate()).cap if P.hidden_amounts else \
            units_down(P.payment_cap, w.rate())
        if most > cap:
            return f"it could come to {most} {cur}, over the most one payment can carry"
        fee = fee_for(P, [{"payee": "x", "amount": most}], w.rate())
        if most + fee > self.free(cur):
            return f"the counter cannot pay out {most} {cur} now"
        return None

    def pay_across(self, payer, payer_cur, payee_account, payee_cur, amount):

        if payer_cur not in XCUR or payee_cur not in XCUR:
            raise Refused("the counter does not trade that currency")
        if head_currency(self.lab.roster, payer.head) != payer_cur:
            raise Refused(f"the payer's account is not in {payer_cur}")
        si, bi = XCUR.index(payer_cur), XCUR.index(payee_cur)
        with self.lock:
            with self.counter.lock:
                jury = self._jury(payer)
                try:
                    if jury is False:
                        out, token = None, None
                    else:
                        out, token = self.counter.quote(si, bi, amount, self.node, jury)
                except ValueError as e:
                    raise Refused(str(e))
                lo, hi = (out, out) if out is not None else self.counter.bounds(si, bi, amount)
            why = self._out_why(payee_cur, lo, hi)
            try:
                if why:
                    raise Refused(why)
                leg_in = payer.pay([{"payee": self.acct[payer_cur].account, "amount": amount}])
            except BaseException:
                if token is not None:
                    self.counter.cancel(token)
                raise
            if token is not None and not self.counter.current(token):

                self.counter.cancel(token)
                out = None
            x = Owed(leg_in, payer, payer_cur, amount, payee_account, payee_cur, out, hi)
            self.owed.append(x)
            self._step(x)
            return leg_in, x.leg_out if x.paid else None, x.out

    def _jury(self, payer):

        board = getattr(self.counter, "limits", None)
        if board is None:
            return None
        R = self.lab.roster
        if board.epoch is not None and board.epoch != R.current():
            board.rekey(self.lab)
        places = signer_places(self.lab.P, R, payer.head)
        jury = [s for s in places if s in board.nodes][:board.jury]
        if len(jury) != board.jury:
            return False
        return jury

    def _ready(self, w):

        if w.last is not None and acceptance_ok(self.lab.P, self.lab.roster, w.last):
            w.acceptance(w.last)

    def _step(self, x):
        try:
            if x.folded is None:
                if acceptance_ok(self.lab.P, self.lab.roster, x.leg_in) and x.payer.last is x.leg_in:
                    x.payer.acceptance(x.leg_in)
                w = self.acct[x.sell]
                self._ready(w)
                x.folded = w.pay([], [self.lab.credit(x.leg_in, 0)])
            if x.out is None and x.bid is None:
                who = f"desk:{x.leg_in.digest().hex()}"
                self._fund(who, x)
                x.bid = self.counter.queue(who, XCUR.index(x.sell), XCUR.index(x.buy), x.amount)
            if x.out is not None and x.leg_out is None:
                w = self.acct[x.buy]
                self._ready(w)
                x.leg_out = w.pay([{"payee": x.payee, "amount": x.out}])
            if x.leg_out is not None and not x.paid:
                w = self.acct[x.buy]
                if acceptance_ok(self.lab.P, self.lab.roster, x.leg_out):
                    w.acceptance(x.leg_out)
                x.paid, x.why = True, None
                self.owed.remove(x)
        except Exception as e:
            x.why = str(getattr(e, "why", None) or e) or type(e).__name__
        return x.paid

    def _fund(self, who, x):

        f = getattr(self.counter, "funds", None)
        if f is None:
            return
        k = XCUR.index(x.sell)
        if hasattr(f, "ledger"):
            have = f.bal.get(who, [0] * len(XCUR))[k]
            if x.amount > have:
                f.fund(x.folded.digest(), who, k, x.amount - have)
            return
        b = f.bal.setdefault(who, [0] * len(XCUR))
        b[k] += max(0, x.amount - b[k])

    def _paid_out(self, who, buy, got):

        f = getattr(self.counter, "funds", None)
        if f is not None and hasattr(f, "ledger"):
            if who in f.bal:
                f.pay_out(who, XCUR.index(buy), got)
            return
        if f is not None and who in f.bal:
            f.bal[who][XCUR.index(buy)] -= got
            if not any(f.bal[who]):
                del f.bal[who]

    def _heads_on(self):
        if not getattr(self.lab.P, "counter_head_funds", False):
            raise Refused("deposits from account heads need Params.counter_head_funds")
        if getattr(self.counter, "funds", None) is None:
            raise Refused("the counter has no funds")

    def deposit(self, wallet, cur, amount):

        self._heads_on()
        if cur not in XCUR or head_currency(self.lab.roster, wallet.head) != cur:
            raise Refused(f"the bidder's account is not in {cur}")
        if type(amount) is not int or amount <= 0:
            raise Refused("a deposit is a whole number of minor units above 0")
        with self.lock:
            leg = wallet.pay([{"payee": self.acct[cur].account, "amount": amount}])
            if acceptance_ok(self.lab.P, self.lab.roster, leg) and wallet.last is leg:
                wallet.acceptance(leg)
            w = self.acct[cur]
            self._ready(w)
            folded = w.pay([], [self.lab.credit(leg, 0)])
            ref = folded.digest()
            used = self.__dict__.setdefault("deposit_refs", set())
            if ref in used:
                raise Refused("this credit already funded a deposit")
            k = XCUR.index(cur)
            f = self.counter.funds
            with self.counter.lock:
                if hasattr(f, "ledger"):
                    f.fund(ref, wallet.account, k, amount)
                else:
                    f.bal.setdefault(wallet.account, [0] * len(XCUR))[k] += amount
            used.add(ref)
            self.__dict__.setdefault("deposited", [0] * len(XCUR))[k] += amount
            return folded

    def withdraw(self, account, cur, amount, to=None):

        self._heads_on()
        k = XCUR.index(cur)
        f = self.counter.funds
        with self.lock:
            with self.counter.lock:
                if type(amount) is not int or amount <= 0 or f.bal.get(account, [0] * len(XCUR))[k] < amount:
                    raise Refused("more than the bidder holds free in the funds")
                if hasattr(f, "ledger"):
                    f.pay_out(account, k, amount)
                else:
                    f.bal[account][k] -= amount
            w = self.acct[cur]
            self._ready(w)
            cert = w.pay([{"payee": to or account, "amount": amount}])
            if acceptance_ok(self.lab.P, self.lab.roster, cert):
                w.acceptance(cert)
            self.__dict__.setdefault("deposited", [0] * len(XCUR))[k] -= amount
            return cert

    def backed(self):

        f = self.counter.funds
        return [sum(v[k] for v in f.bal.values()) + sum(l[2] for l in f.locks.values() if l[1] == k)
                for k in range(len(XCUR))]

    def settle(self):

        with self.lock:
            for x in list(self.owed):
                self._step(x)
            return list(self.owed)

    def auction(self):

        with self.lock:
            for x in self.waiting:
                if x.bid is None:
                    self._step(x)
            with self.counter.lock:
                p, _, _ = self.counter.auction()
                bought = self.counter.last.bought
            outs = []
            for x in [x for x in self.waiting if x.bid is not None]:
                got = bought.get(x.bid[0], 0)
                if got < 1:
                    x.bid, x.why = None, "the auction did not fill this bid"
                    self._step(x)
                    continue
                x.out = x.most = got
                self._paid_out(f"desk:{x.leg_in.digest().hex()}", x.buy, got)
                self._step(x)
                outs.append((x.payee, x.buy, got, x.leg_out if x.paid else None))
            return p, outs
