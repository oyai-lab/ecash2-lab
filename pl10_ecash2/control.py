"""pl10 CONTROL: the roster consortium's side of the current eCash 2, run by the lab.

Rule: a proven silent node loses its whole stake and its seat; no partial penalty, no escalation.

Control holds the roster (core.Roster) and the strike book (ControlledBook, a strike.StrikeBook). In every mode
it decides: it opens the strike request, publishes the roster's randomness, gathers the drawn witnesses'
testimony, checks it, records the strike, and burns the node (core.burn: the whole stake to zero, the seat
tombstoned, a new roster epoch without it); the replacement eCash 2 picks (strike.pick_replacement) then signs the
struck place, and the payment completes.

Every decision goes into control's journal; the payment work run under the kernel's heartbeat returns the journal
entries of that payment, so each lands in the kernel's evidence log as part of that epoch's record.

fill() is strike.fill's sequence, step for step (ask the places not yet asked; ask replacements already assigned,
F10; stage-one guard, F3; strike in place order only while the shortfall fits the slot's draws, F2; wait out the ping
window, F1; publish the randomness; draw; testimony; void on a signed answer, A; strike_cert; ask the replacement).
The one difference is where the ping runs: strike.witness() pings from the caller's process, which works only when
every checker is an object there; here each drawn witness pings the node from its own node over its own link (node
op "testify"), and signs "no answer" only if the node does not answer within the ping timeout.
"""
from __future__ import annotations

import hashlib
import threading
import time
from concurrent.futures import ThreadPoolExecutor

from ecash2.core import (Certificate, Lab, Net, Refused, Roster, Silent, Stall, burn, entry_valid, head_digest,
                         lapse_cert_ok, one_hex, ring_cert_ok, sigs_ok, signer_places, stage1_applies, valid_signers, verifier_places,
                         wire_msg)
from ecash2 import ring as ringmod
from ecash2 import strike
from nacl.exceptions import BadSignatureError

from .node import roster_state
from .wire import LinkDown, SeatProxy, link_for


def fan_out(items, fn, width: int = 64):
    """Calls to every seat at once, results in the order of items (with 1,000 seats on five continents
    a one-by-one fan-out of keys, wires and peers took minutes per rung; the calls themselves are unchanged). An
    exception in any call is raised here, as the one-by-one loop raised it."""
    items = list(items)
    if len(items) <= 1:
        return [fn(x) for x in items]
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=min(width, len(items))) as ex:
        return list(ex.map(fn, items))


def _hex(b):
    return b.hex() if isinstance(b, (bytes, bytearray)) else b


# ---------------------------------------------------------------------------------------------- the book
class ControlledBook(strike.StrikeBook):
    """eCash 2's StrikeBook with one addition: before a strike takes effect, its record goes to `gate`, and every
    step is journaled. gate(record) -> (accepted, by). The gate is control's own check. A refusal raises Refused before StrikeBook._strike runs, so nothing is recorded paid or burned."""

    def __init__(self, P, roster, journal, gate, clock=time.monotonic, sleep=time.sleep, path=None):
        # path: eCash 2's durable book (StrikeBook path=, step 1'): every change committed before it takes effect,
        # replayed when a book is opened on the same file. None keeps the book in memory (the earlier tests).
        super().__init__(P, roster, clock=clock, sleep=sleep, path=path)
        self._journal, self._gate = journal, gate

    def open_request(self, node, slot, place):
        req = super().open_request(node, slot, place)
        self._journal("strike_request", node=node, slot=_hex(slot), place=place, req=_hex(req))
        return req

    def open_cert_request(self, cert, node, place, toll):
        # strike_admit ( step 1''): the case is admitted from the payer's certificate, with a one-use
        # toll and the account's limit, every check before any work; the bare-slot open_request is then refused.
        req = super().open_cert_request(cert, node, place, toll)
        r = self.requests[req]
        self._journal("strike_request", node=node, slot=_hex(r["slot"]), place=place, req=_hex(req),
                      admitted="certificate", toll=toll.get("id"), toll_amount=toll.get("amount"),
                      epoch_frozen=r["epoch"])
        return req

    def publish_randomness(self, req_id):
        rand = super().publish_randomness(req_id)
        self._journal("randomness_published", req=_hex(req_id), rand=_hex(rand), draws_left=self.draws_left(
            self.requests[req_id]["slot"]))
        return rand

    def answer(self, req_id, record, sig):
        ok = super().answer(req_id, record, sig)
        self._journal("voided_rule_A", req=_hex(req_id), node=self.requests[req_id]["node"],
                      reason="the node answered its ping, signed: the request is void for good (rule A)")
        return ok

    def _strike(self, req_id, body, testimony, replacement, extra=None):
        # ecash2 f566389 adds extra (the 19-message slot's statement S(T) and head ref); passed through unchanged.
        r = self._req(req_id)
        # From ecash2 499342a (step 1'', F8) the book passes the replacement as a callable, ranked only after the
        # testimony checks. Keep that order: rank it here only when the testimony already passes the judge's own
        # check; otherwise record no replacement and leave the callable to StrikeBook._strike (which refuses first).
        if callable(replacement):
            replacement = replacement() if testimony_ok(self, req_id, testimony) else replacement
        record = {"req": _hex(req_id), "node": r["node"], "slot": _hex(r["slot"]), "place": r["place"],
                  "body": _hex(body), "replacement": None if callable(replacement) else replacement, "epoch": r["epoch"],
                  "testimony": sorted(testimony), "need": self.P.strike_need}
        accepted, by = self._gate(record, req_id, testimony)
        self._journal("strike_decision", accepted=bool(accepted), by=by, **record)
        if not accepted:
            raise Refused(f"strike: not accepted ({by}); nothing burned")
        stake_before = self.roster.stake.get(r["node"], 0)
        out = super()._strike(req_id, body, testimony, replacement, extra)
        self._journal("struck", node=r["node"], slot=_hex(r["slot"]), replacement=replacement,
                      stake_before=stake_before, stake_after=self.roster.stake.get(r["node"], 0),
                      burned=out.get("burned"), tombstoned=r["node"] in self.roster.tombstoned,
                      roster_epoch_opened=out.get("opened"), by=by)
        return out


def testimony_ok(book, req_id, testimony) -> bool:
    """What a judge of a strike checks for itself: every witness in the draw fixed by the published randomness, every
    signature on "no answer" good under the witness's key of the request's epoch, and at least strike_need of them."""
    r = book.requests.get(req_id)
    if r is None or r["rand"] is None:
        return False
    drawn = set(book.draw(req_id))
    msg = strike.no_answer_msg(req_id, r["node"], r["slot"])
    good = 0
    for seat, sig in testimony.items():
        if seat not in drawn:
            return False
        k = book.roster.epochs[r["epoch"]].get(seat)
        try:
            from nacl.signing import VerifyKey
            VerifyKey(bytes.fromhex(k)).verify(msg, sig)
        except (BadSignatureError, ValueError, TypeError, AttributeError):
            return False
        good += 1
    return good >= book.P.strike_need


# ---------------------------------------------------------------------------------------------- the lab
class NetLab(Lab):
    """core.Lab's interface (open_account, wire, credit) with every checker in a node, reached through SeatProxy.
    The roster is made here from the keys the nodes report; Lab.__init__ (which makes local checkers) is not run."""

    def __init__(self, P, homes: dict, keys: dict, call, stake: int = 22_000_000):
        self.P, self.roster, self.net, self.memdir = P, Roster(), Net(), None
        self.gf, self.wire_count, self.homes, self._callf = None, 0, dict(homes), call
        names = sorted(homes)
        for s in names:
            self.net.checkers[s] = SeatProxy(s, homes[s], call, P.call_timeout + 0.5)
            self.roster.stake[s] = stake
        r = self.roster                                # as core.Lab sets its roster
        r.tombstone_reepoch = P.fixes["tombstone"]
        r.burn_by_tenure = P.fixes["burn_by_tenure"]
        r.wire_horizon = P.unbond_epochs if P.fixes["wire_horizon"] else None
        r.windows_in_time = P.fixes["windows_in_time"]
        r.batch_signatures = P.batch_signatures
        r.sign_key_sound = P.fixes["sign_key_sound"]
        r.new_epoch({s: keys[s][0] for s in names}, {s: (keys[s][1], keys[s][2]) for s in names},
                    P.fixes["proof_of_possession"], P.fixes["tombstone"], P.fixes["bls_key_unique"],
                    P.fixes["sign_key_unique"])
        self.checkers = [self.net.checkers[s] for s in names]

    def wire(self, payee: str, amount: int, rail="ACH", cur="USD") -> dict:
        self.wire_count += 1
        w = {"rail": rail, "ext_id": f"{rail}-{self.wire_count:08d}", "amount": amount, "payee": payee,
             "epoch": self.roster.current()}
        if cur != "USD":
            w["cur"] = cur
        def one(s):
            try:
                return s, self._callf(self.homes[s], ("wire", s, w), self.P.call_timeout)
            except (LinkDown, Silent):
                return s, None
        q = {s: v for s, v in fan_out(sorted(self.homes), one) if v is not None}
        return {"kind": "wire", "wire": w, "quorum": q}

    def set_behavior(self, seats, behavior):
        for s in seats:
            self._callf(self.homes[s], ("set_behavior", s, behavior), self.P.call_timeout)


class Control:
    """The CONTROL component. `mode` is read from the kernel's Dispatch of the payment in progress."""

    def __init__(self, P, homes: dict, key: bytes, ping_timeout: float = 0.6, book_path=None):
        self.P, self.key, self.ping_timeout = P, key, ping_timeout
        self.book_path = book_path
        self.homes = dict(homes)
        self.links, self.acked = {}, {}
        self._state_lock = threading.Lock()
        self.journal_rows: list = []
        self.mode = "1"
        self.kernel_epoch = None
        self.book = None
        keys = dict(fan_out(sorted(homes.items()), lambda sa: (sa[0], self._plain(sa[1], ("keys", sa[0]), 10.0))))
        self.lab = NetLab(P, homes, keys, self.call)
        self.book = ControlledBook(P, self.lab.roster, self.journal, self.gate, path=book_path)
        self.wallets: dict = {}
        self.stalled: dict = {}

    # ------------------------------------------------------------------ links, with the ledger piggybacked
    def _link(self, addr):
        lk = self.links.get(tuple(addr))
        if lk is None:
            lk = self.links.setdefault(tuple(addr), link_for(addr, self.key))
        return lk

    def _plain(self, addr, msg, timeout):
        return self._link(addr).call(msg, timeout)

    def ledger(self):
        with self._state_lock:
            blob = roster_state(self.lab.roster, self.book) if self.book is not None else \
                roster_state(self.lab.roster, None)
            return hashlib.sha256(blob).hexdigest(), blob

    def call(self, addr, msg, timeout):
        """Every control call to a node carries the ledger when the node's copy is older (op "v")."""
        addr = tuple(addr)
        digest, blob = self.ledger()
        out = self._plain(addr, ("v", digest, None if self.acked.get(addr) == digest else blob, msg), timeout)
        if out == ("stale",):
            out = self._plain(addr, ("v", digest, blob, msg), timeout)
        self.acked[addr] = digest
        return out[1]

    def push_peers(self):
        fan_out(sorted(set(self.homes.values())),
                lambda a: self._plain(a, ("peers", dict(self.homes), self.ping_timeout), 10.0))

    # ------------------------------------------------------------------ journal and gate
    def journal(self, kind, **body):
        row = {"kind": kind, "kernel_epoch": self.kernel_epoch, "mode": self.mode, **body}
        self.journal_rows.append(row)
        return row

    def gate(self, record, req_id, testimony):
        check = lambda: testimony_ok(self.book, req_id, testimony)
        return bool(check()), "control"

    # ------------------------------------------------------------------ strike orchestration
    def _testify(self, req, head, w):
        r = self.book.requests[req]
        return self.call(self.homes[w], ("testify", w, req, r["node"], r["slot"], head, self.homes[r["node"]]),
                         self.ping_timeout + self.P.call_timeout + 1.0)

    def fill(self, wallet, cert) -> dict:
        """strike.fill's steps (see the module docstring); the ping runs at each witness's node."""
        P, R, book = wallet.P, wallet.roster, self.book
        head = cert.body["old_head"]
        slot, places = head_digest(head), signer_places(P, R, head)
        snap = lambda: Certificate(cert.body, dict(cert.sigs), list(cert.skips), cert.prev, cert.folds, cert.accept,
                                   cert.owner, cert.releases)
        for s in places:
            if s in cert.sigs or s in cert.skips:
                continue
            try:
                a = wallet.net.checkers[s].sign(snap())
                if entry_valid(P, R, cert, s, a):
                    cert.sigs[s] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
                    continue
            except (Silent, Refused):
                pass
            cert.skips.append(s)
        out = {}
        for node in places:                            # F10
            rep = book.replaced.get(node)
            if rep is None or node not in book.struck_nodes.get(slot, ()) or rep in cert.sigs:
                continue
            try:
                a = wallet.net.checkers[rep].sign(snap(), for_node=node)
            except (Silent, Refused, KeyError):
                continue
            cert.sigs[rep] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
            out[node] = rep

        def short():
            return P.n - len(valid_signers(P, R, cert, places))

        if stage1_applies(P, cert.body, R):            # F3
            self.journal("no_strike", reason="stage one applies (F3)")
            return out
        for node in [s for s in places if s in cert.skips and s not in cert.sigs]:
            if short() <= 0 or short() > book.draws_left(slot):
                if short() > 0:
                    self.journal("no_strike", node=node, reason="the shortfall does not fit the slot's draws (C, F2)",
                                 short=short(), draws_left=book.draws_left(slot))
                break
            try:
                if getattr(P, "strike_admit", False):  # step 1'': from the certificate, with a toll (strike.fill's form)
                    req = book.open_cert_request(cert, node, places.index(node), strike.wallet_toll(wallet))
                else:
                    req = book.open_request(node, slot, places.index(node))
            except Refused as e:
                self.journal("no_strike", node=node, reason=str(e))
                continue
            wait = book.requests[req]["not_before"] - book.clock()
            if wait > 0:                               # F1: the node gets the whole window
                book.sleep(wait)
            try:
                book.publish_randomness(req)
            except Refused as e:
                self.journal("no_strike", node=node, reason=str(e))
                break
            drawn = book.draw(req)
            with ThreadPoolExecutor(max_workers=max(1, len(drawn))) as ex:
                futs = {w: ex.submit(self._testify, req, head, w) for w in drawn}
                answers = {}
                for w, f in futs.items():
                    try:
                        answers[w] = f.result()
                    except (Silent, LinkDown, Refused, ValueError, KeyError):
                        pass                           # a silent or refusing witness gives no testimony
            testimony = {w: a[1] for w, a in answers.items() if a[0] == "no_answer"}
            alive = [a for a in answers.values() if a[0] == "alive"]
            self.journal("testimony", req=_hex(req), node=node, drawn=len(drawn), no_answer=len(testimony),
                         answered=len(alive), silent_witnesses=len(drawn) - len(answers))
            if alive:
                try:
                    book.answer(req, alive[0][1], alive[0][2])        # rule A: a signed answer voids the request
                except Refused as e:
                    self.journal("answer_refused", req=_hex(req), reason=str(e))
            if book.requests[req]["voided"] or len(testimony) < P.strike_need:
                if not book.requests[req]["voided"]:
                    self.journal("no_strike", node=node, reason="too little testimony", got=len(testimony),
                                 need=P.strike_need)
                continue
            try:
                book.strike_cert(req, cert, testimony)
            except Refused as e:
                self.journal("no_strike", node=node, reason=str(e))
                continue
            rep = book.replaced[node]
            try:
                a = wallet.net.checkers[rep].sign(snap(), for_node=node)
            except (Silent, Refused) as e:
                self.journal("replacement_did_not_sign", node=node, replacement=rep, reason=str(e))
                continue
            cert.sigs[rep] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
            self.journal("replacement_signed", node=node, replacement=rep)
            out[node] = rep
        return out

    def pay(self, wallet, outputs, folds=(), **kw):
        """Wallet.pay with fill() when the signatures stall (strike.pay's form). Returns (certificate, struck)."""
        orig, got = wallet.collect, {}

        def collect(req, avoid=(), skip_refusers=False):
            try:
                return orig(req, avoid, skip_refusers)
            except Stall:
                got.update(self.fill(wallet, req))
                why = sigs_ok(wallet.P, wallet.roster, req)
                if why:
                    self.stalled[wallet.account] = req
                    raise Stall("after strikes: " + why)
                return req

        wallet.collect = collect
        try:
            return wallet.pay(outputs, folds, **kw), got
        finally:
            del wallet.collect

    def settle_ring(self, ring: dict, bodies: list, proofs: list, prevs: list | None = None) -> dict:
        """Ring settlement (ecash2 d2b6d52b; Params.ring_settle): every place of every wire's draw is
        asked, at its own node, to sign the ring's digest as its slot's one body (Checker.sign_ring checks K1 to K6
        itself, and R5 when shown prevs[i], the certificate of the head body i spends; ecash2 c600b52); control, as the
        consortium, then checks the certificate (ring_cert_ok) and records it (Roster.record_ring, with prevs: the ring
        credits consumed). (ecash2 f99e152, Params.strike): a wire left short by a silent place is filled as
        a payment is: the place is pinged by drawn witnesses at their own nodes, struck through the gate (the slot
        recorded paid for the ring's digest, StrikeBook.strike_ring), and its replacement signs that ring (for_node).
        Journaled: ring_proposed, ring_signatures, testimony, replacement_signed, ring_recorded or ring_refused."""
        R = self.lab.roster
        prevs = list(prevs) if prevs is not None else [None] * len(bodies)
        dg = ringmod.ring_digest(ring, bodies).hex()
        self.journal("ring_proposed", ring=dg, wires=[ringmod.wire_id(w) for w in ring["wires"]],
                     links=len(ring["links"]), prevs_shown=sum(p is not None for p in prevs))
        sigs, refused, struck = [], {}, {}
        for i, b in enumerate(bodies):
            got = {}
            for s in signer_places(self.P, R, b["old_head"]):
                try:
                    got[s] = self.lab.net.checkers[s].sign_ring(ring, bodies, proofs, i, prev=prevs[i])
                except (Silent, Refused, LinkDown) as e:
                    refused[f"{i}:{s}"] = f"{type(e).__name__}: {e}"[:120]
            sigs.append(got)
        self.journal("ring_signatures", ring=dg, signed=[sorted(x) for x in sigs], refused=refused)
        if getattr(self.P, "strike", False):
            for i, b in enumerate(bodies):
                if len(sigs[i]) < self.P.n:
                    got = self._ring_fill(ring, bodies, proofs, i, prevs[i], sigs[i], refused)
                    if got:
                        struck[i] = got
        why = ring_cert_ok(self.P, R, ring, bodies, sigs, prevs)
        if why is None:
            with self._state_lock:
                why = R.record_ring(self.P, ring, bodies, proofs, sigs, prevs)
        if why is None:
            names = [ringmod.ring_nul(ringmod.wire_id(ring["wires"][j]), o) for (j, o), _d, _n in ring["links"]]
            self.journal("ring_recorded", ring=dg, consumed=names, decided_by="control (the consortium)")
        else:
            self.journal("ring_refused", ring=dg, why=why)
        return {"ring": dg, "sigs": sigs, "refused": refused, "why": why, "struck": struck}

    def _ring_fill(self, ring, bodies, proofs, i, prev, sigs: dict, refused: dict) -> dict:
        """for wire i of a ring (strike.fill_ring's steps, with the strike itself as in fill()): replacements
        already assigned in the slot sign first; then each place that gave nothing is pinged by drawn witnesses, struck
        (StrikeBook.strike_ring, through the gate) and its replacement asked to sign the ring for it. sigs is filled
        in place. Returns node -> replacement. Step 1 is open_request; with Params.strike_admit on, open_ring_request
        needs a toll from the payer, which this lab's control does not hold (journaled as no_strike)."""
        P, R, book = self.P, self.lab.roster, self.book
        head = bodies[i]["old_head"]
        slot, places = head_digest(head), signer_places(P, R, head)
        out = strike.fill_ring(self.lab.net, book, ring, bodies, proofs, i, prev, sigs)
        for node in [s for s in places if s not in sigs and s not in out]:
            if len(sigs) >= P.n or (P.n - len(sigs)) > book.draws_left(slot):
                if len(sigs) < P.n:
                    self.journal("no_strike", wire=i, node=node, reason="the shortfall does not fit the slot's draws",
                                 short=P.n - len(sigs), draws_left=book.draws_left(slot))
                break
            try:
                if getattr(P, "strike_admit", False):
                    raise Refused("strike: open_ring_request needs the payer's toll (not held by control)")
                req = book.open_request(node, slot, places.index(node))
            except Refused as e:
                self.journal("no_strike", wire=i, node=node, reason=str(e))
                continue
            wait = book.requests[req]["not_before"] - book.clock()
            if wait > 0:
                book.sleep(wait)
            try:
                book.publish_randomness(req)
            except Refused as e:
                self.journal("no_strike", wire=i, node=node, reason=str(e))
                break
            drawn = book.draw(req)
            with ThreadPoolExecutor(max_workers=max(1, len(drawn))) as ex:
                futs = {w: ex.submit(self._testify, req, head, w) for w in drawn}
                answers = {}
                for w, f in futs.items():
                    try:
                        answers[w] = f.result()
                    except (Silent, LinkDown, Refused, ValueError, KeyError):
                        pass
            testimony = {w: a[1] for w, a in answers.items() if a[0] == "no_answer"}
            alive = [a for a in answers.values() if a[0] == "alive"]
            self.journal("testimony", req=_hex(req), wire=i, node=node, drawn=len(drawn), no_answer=len(testimony),
                         answered=len(alive), silent_witnesses=len(drawn) - len(answers))
            if alive:
                try:
                    book.answer(req, alive[0][1], alive[0][2])
                except Refused as e:
                    self.journal("answer_refused", req=_hex(req), reason=str(e))
            if book.requests[req]["voided"] or len(testimony) < P.strike_need:
                if not book.requests[req]["voided"]:
                    self.journal("no_strike", wire=i, node=node, reason="too little testimony", got=len(testimony),
                                 need=P.strike_need)
                continue
            try:
                book.strike_ring(req, ring, bodies, proofs, i, prev, testimony)
            except Refused as e:
                self.journal("no_strike", wire=i, node=node, reason=str(e))
                continue
            rep = book.replaced[node]
            try:
                sigs[rep] = self.lab.net.checkers[rep].sign_ring(ring, bodies, proofs, i, prev=prev, for_node=node)
            except (Silent, Refused, LinkDown) as e:
                self.journal("replacement_did_not_sign", wire=i, node=node, replacement=rep, reason=str(e)[:120])
                continue
            self.journal("replacement_signed", wire=i, node=node, replacement=rep)
            out[node] = rep
        return out

    def lapse_wire(self, pw: dict, head: dict, now: int) -> dict:
        """The lapse of a pending wire after its deadline ( ; Checker.sign_lapse): every place of the
        head's draw is asked, at its own node, to sign the lapse as its slot's one body, on `now` as its own clock.
        Upstream keeps no record of a lapse in the roster, so control only gathers, checks the certificate with
        upstream's lapse_cert_ok and journals: lapse_proposed, lapse_signatures, lapse_checked. A place that already signed the ring (or anything else) in that slot refuses."""
        R = self.lab.roster
        req = dict(pw, head=head)
        wid = ringmod.wire_id(pw)
        self.journal("lapse_proposed", wire=wid, deadline=pw["deadline"], now=int(now))
        got, refused = {}, {}
        for s in signer_places(self.P, R, head):
            try:
                got[s] = self.lab.net.checkers[s].sign_lapse(req, int(now))
            except (Silent, Refused, LinkDown) as e:
                refused[s] = f"{type(e).__name__}: {e}"[:120]
        self.journal("lapse_signatures", wire=wid, signed=sorted(got), refused=refused)
        why = lapse_cert_ok(self.P, R, pw, head, got)       # upstream's checker of the gathered lapse
        self.journal("lapse_checked", wire=wid, ok=why is None, why=why)
        return {"wire": wid, "sigs": got, "refused": refused, "complete": len(got) == self.P.m and why is None,
                "why": why}

    def retry(self, wallet):
        """The stalled payment of `wallet` again, on the same certificate (strike_wallet_test's F10 retry): fill(),
        then, if it now checks, the wallet's own advance and acceptance, as Wallet.pay does after collect."""
        cert = self.stalled.get(wallet.account)
        if cert is None:
            raise KeyError("no stalled payment")
        got = self.fill(wallet, cert)
        why = sigs_ok(wallet.P, wallet.roster, cert)
        if why:
            raise Stall("after strikes: " + why)
        del self.stalled[wallet.account]
        wallet.advance(cert)
        if wallet.P.fixes["predecessor_acceptance"]:
            try:
                wallet.acceptance(cert)
            except (Refused, Silent) as e:
                wallet.accept_error = getattr(e, "why", str(e))
        return cert, got
