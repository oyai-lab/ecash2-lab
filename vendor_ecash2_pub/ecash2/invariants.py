import json
import sqlite3
import threading

from . import core
from .core import binding_digest, body_digest, credit_nullifier, wire_nullifier

class Violation(AssertionError):
    def __init__(self, inv, why):
        super().__init__(f"{inv}: {why}")
        self.inv = inv

ASSUMED_ON = ("predecessor_acceptance", "opening_acceptance", "verifier_evidence_required", "consume_quorum", "nullifier",
              "wire_once", "atomic_reservation", "abandon_by_signers", "skip_cap", "two_signatures_confess", "evidence_filter",
              "canonical_types", "fold_body_binding", "verifier_recheck_folds", "credit_own_acceptance", "release_path",
              "release_spent_head", "owner_auth", "recipient_auth", "burn_by_tenure")

def check_params(P):

    off = [k for k in ASSUMED_ON if not P.fixes[k]]
    if off:
        raise Violation("I0", f"safeguards the proofs assume are off: {', '.join(off)}")
    if not (0 < P.n <= P.m < 2 * P.n and 0 < P.u <= P.v < 2 * P.u):
        raise Violation("I0", f"quorums do not overlap: {P.n} of {P.m}, {P.u} of {P.v}")

class SeatGuard:

    def __init__(self, checker, path=None):
        self.c, self.lock = checker, threading.Lock()
        self.db = sqlite3.connect(path or ":memory:", check_same_thread=False)
        self.db.execute("pragma synchronous=full")
        self.db.execute("create table if not exists rec(k text primary key, v text)")
        self.signed, self.vouched, self.used, self.fate = "signed", "vouched", "used", "fate"
        self.inner = {k: getattr(checker, k) for k in ("sign", "accept", "approve", "consume", "abandon")}
        checker.sign, checker.accept, checker.approve = self.sign, self.accept, self.approve
        checker.consume, checker.abandon = self.consume, self.abandon
        checker.guard = self

    def _once(self, inv, table, key, val, what):
        k, val = f"{table}:{key!r}", repr(val)
        with self.lock, self.db:
            self.db.execute("insert or ignore into rec values(?,?)", (k, val))
            had = self.db.execute("select v from rec where k=?", (k,)).fetchone()[0]
        if had != val:
            raise Violation(inv, f"{self.c.seat} was about to {what} a second time, differently")

    def _move(self, key, val, path_ok):

        k, val = f"{self.used}:{key!r}", repr(val)
        with self.lock, self.db:
            row = self.db.execute("select v from rec where k=?", (k,)).fetchone()
            if row is not None and row[0] != val and not path_ok(row[0]):
                raise Violation("I3", f"{self.c.seat} was about to move a credit along no release from the use it holds")
            self.db.execute("insert or replace into rec values(?,?)", (k, val))

    def sign(self, req):
        req = core.deser(core.ser(req)) or req
        out = self.inner["sign"](req)
        if self.c.behavior == "honest":
            b, old = req.body, req.body["old_head"]
            self._once("I1", self.signed, (old["account"], old["index"]), body_digest(b), "sign for a head")
            self._once("I4", self.fate, binding_digest(b), "sign", "decide the fate of a transition")
        return out

    def abandon(self, body, owner):
        body = json.loads(core.canon(body))
        out = self.inner["abandon"](body, owner)
        if self.c.behavior == "honest" and self.c.P.fixes["abandon_by_signers"]:
            self._once("I4", self.fate, binding_digest(body), "abandon", "decide the fate of a transition")
        return out

    def _vouch(self, cert):
        old = cert.body["old_head"]
        self._once("I2", self.vouched, (old["account"], old["index"]), cert.digest(), "vouch for a head")

    def accept(self, cert):
        cert = core.deser(core.ser(cert)) or cert
        out = self.inner["accept"](cert)
        if self.c.behavior == "honest":
            self._vouch(cert)
        return out

    def _use(self, role, fold, consumer, binding):
        key = (role, credit_nullifier(fold["cert_obj"], fold["out"], self.c.P))
        if fold.get("releases"):
            P, roster = self.c.P, self.c.roster

            def from_held(held):
                for r in fold["releases"]:
                    b = core.rel_binding(P, r) if isinstance(r, dict) else None
                    if b is not None and held == repr((consumer, b)) and core.abandonment_ok(P, roster, r, consumer, b) is None:
                        return True
                return False
            self._move(key, (consumer, binding), from_held)
        else:
            self._once("I3", self.used, key, (consumer, binding), "let a credit be used")

    def approve(self, fold, consumer, consumer_head):
        out = self.inner["approve"](fold, consumer, consumer_head)
        if self.c.behavior == "honest" and fold["kind"] != "wire":
            self._vouch(fold["cert_obj"])
            self._use("verifier", fold, consumer, consumer_head)
        return out

    def consume(self, fold, consumer, consumer_head):
        out = self.inner["consume"](fold, consumer, consumer_head)
        if self.c.behavior == "honest":
            self._use("signer", fold, consumer, consumer_head)
        return out

def conserves(body, values) -> bool:

    old, new = body["old_head"], body["new_head"]
    nums = [old["balance"], old["fee_credit"], new["balance"], new["fee_credit"], body["fee"], *values,
            *(o["amount"] for o in body["outputs"])]
    return all(type(x) is int and x >= 0 for x in nums) and \
        old["balance"] + old["fee_credit"] + sum(values) == \
        new["balance"] + new["fee_credit"] + sum(o["amount"] for o in body["outputs"]) + body["fee"]

class NetWatch:

    def __init__(self, lab):
        check_params(lab.P)
        self.stopped = None
        self.lab, self.heads, self.uses, self.burned = lab, {}, {}, 0
        self.bal, self.live, self.fees, self.wired = {}, {}, 0, 0
        for c in lab.net.checkers.values():
            SeatGuard(c)
        add = lab.net.add

        def guarded(c):
            add(c)
            SeatGuard(c)
        lab.net.add = guarded

    def see(self, cert) -> bool:

        if self.stopped:
            raise self.stopped
        try:
            return self._see(cert)
        except Violation as v:
            self.stopped = v
            raise

    def _see(self, cert) -> bool:
        P, roster = self.lab.P, self.lab.roster
        if core.cert_valid(P, roster, cert) or core.acceptance_ok(P, roster, cert):
            return False
        body, d = cert.body, cert.digest()
        head = (body["old_head"]["account"], body["old_head"]["index"])
        if self.heads.setdefault(head, d) != d:
            raise Violation("I6", f"two transitions of head {head[1]} of {head[0][:8]} count")
        folds, values, here = cert.folds or [], [], set()
        for f in folds:
            nul = wire_nullifier(f["wire"]) if f["kind"] == "wire" else credit_nullifier(f["cert_obj"], f["out"], P)
            if nul in here:
                raise Violation("I7", "one credit or wire is used twice in one transition that counts")
            here.add(nul)
            if self.uses.setdefault(nul, d) != d:
                raise Violation("I7", "one credit or wire is used by two transitions that count")
            values.append(f["wire"]["amount"] if f["kind"] == "wire" else core.output_value(P, f["cert_obj"].body["outputs"][f["out"]]))
        if P.hidden_amounts or (head, "ledger") in self.heads:
            return True
        self.heads[(head, "ledger")] = d
        if not conserves(body, values):
            raise Violation("I5", "the figures of a transition that counts do not add up")
        for f, v in zip(folds, values):
            if f["kind"] == "wire":
                self.wired += v
            else:
                nul = credit_nullifier(f["cert_obj"], f["out"], P)
                if self.live.pop(nul, None) != v:
                    raise Violation("I7", "a credit was used that is not there to use")
        new = body["new_head"]
        self.bal[new["account"]] = new["balance"] + new["fee_credit"]
        self.fees += body["fee"]
        for i, o in enumerate(body["outputs"]):
            self.live[credit_nullifier(cert, i, P)] = o["amount"]
        self.ledger()
        return True

    def ledger(self):

        held = sum(self.bal.values()) + sum(self.live.values()) + self.fees
        if held != self.wired:
            raise Violation("I8", f"{held} held, {self.wired} wired in")

    def seats(self):

        bad = [s for s in self.lab.roster.tombstoned if self.lab.net.checkers[s].behavior == "honest"]
        if bad:
            raise Violation("I9", f"honest seats burned: {bad[:3]}")

def attach(lab) -> NetWatch:
    return NetWatch(lab)

import os as _os
STAKE_BOOKS = _os.environ.get("ECASH2_I10") == "1"

def stake_books(roster, paid_in: dict):

    if not STAKE_BOOKS:
        return None
    hold = getattr(roster, "hold", None)
    if hold is None:
        return None
    seats = set(paid_in) | {d["seat"] for d in hold.deposits.values()}
    for s in sorted(seats):
        deps = [d for d in hold.deposits.values() if d["seat"] == s]
        opened = sum(d["amount"] for d in deps)
        if opened > paid_in.get(s, 0):
            raise Violation("I10", f"{s}: deposits opened {opened} > paid in {paid_in.get(s, 0)} (I10a)")
        held = sum(d["amount"] for d in deps if d["state"] == "held")
        rost = roster.stake.get(s, 0) + sum(v for (ps, _), v in roster.past_bonds.items() if ps == s)
        if held != rost:
            raise Violation("I10", f"{s}: Hold holds {held}, roster holds {rost} (I10b)")
    store = roster.__dict__.get("stake_store")
    if store is not None:
        import importlib, json
        slash = importlib.import_module(__package__ + ".slash")
        rec = store.load()
        if rec is None:
            raise Violation("I10", "stake file has no record (I10c)")
        waiting = roster.__dict__.get("holder_paid") or {}
        if waiting and "holder_paid" not in rec.get("roster", {}):
            raise Violation("I10", f"stake paid in and waiting for its epoch ({sum(a for a, _ in waiting.values())}) "
                                   f"is not in the file record (I10c)")
        snap = getattr(slash, "snapshot", None)
        if snap is not None and json.dumps(rec, sort_keys=True) != json.dumps(snap(roster), sort_keys=True):
            raise Violation("I10", "the file record differs from the live stake books (I10c)")
    return None
