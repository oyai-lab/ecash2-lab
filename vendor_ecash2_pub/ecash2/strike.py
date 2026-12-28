import json
import os
import sqlite3
import threading
import time

from nacl.exceptions import BadSignatureError
from nacl.signing import SigningKey, VerifyKey

from .core import strike_use_slot as use_slot_key
from .core import (H, Certificate, Checks, Refused, Silent, Stall, acc_pair, accept_msg, burn, canon, entry_valid, head_digest, one_hex,
                   stage1_applies, owner_auth_ok, seat_signed, signer_places, sigs_ok, valid_signers, verifier_places)

def _on(P):
    if not getattr(P, "strike", False):
        raise Refused("strike: Params.strike is off")

def _von(P):
    _on(P)
    if not getattr(P, "strike_verifier", False):
        raise Refused("strike: Params.strike_verifier is off")

def is_ver(P, place) -> bool:

    return type(place) is int and place >= P.m

def _dkey(P, slot: bytes, place) -> bytes:

    return slot + b"\x01v" if is_ver(P, place) else slot

def tier_cap(P, verifier: bool) -> int:

    c = getattr(P, "strike_cap_checker", 0) if verifier else 0
    return c if c else P.strike_cap

def _rs(P) -> bool:

    return bool(getattr(P, "restrike", False))

def _rss(P) -> bool:

    return bool(getattr(P, "restrike_signer", False))

def _so(P) -> bool:

    return bool(getattr(P, "strike_once", False))

def _ss(P) -> bool:

    return bool(getattr(P, "strike_slot", False))

def rep_links(P, book, slot: bytes, x: str, again: "bool | None" = None) -> list:

    again = _rs(P) if again is None else again
    out, cur, seen = [], x, set()
    while cur in book.struck_nodes.get(slot, ()) and cur not in seen:
        seen.add(cur)
        y = book.rep(slot, cur)
        if y is None:
            break
        out.append((y, book.repe(slot, cur)))
        if not again:
            break
        cur = y
    return out

def ver_target(P, book, slot: bytes, x: str) -> str:

    links = rep_links(P, book, slot, x) if _rs(P) else []
    return links[-1][0] if links else x

def sig_target(P, book, slot: bytes, x: str) -> str:

    links = rep_links(P, book, slot, x, again=True) if _rss(P) else []
    return links[-1][0] if links else x

def _vk(roster, epoch: int, seat: str) -> VerifyKey:
    k = roster.epochs[epoch].get(seat)
    if not k:
        raise ValueError("no key")
    return VerifyKey(bytes.fromhex(k))

def no_answer_msg(req_id: bytes, node: str, slot: bytes) -> bytes:
    return H("strike-no-answer", req_id, node, slot)

def alive_msg(req_id: bytes, node: str, slot: bytes, record) -> bytes:

    return H("strike-alive", req_id, node, slot, canon(record.hex() if isinstance(record, bytes) else record))

def sign_msg(slot: bytes, body: bytes, seat: str) -> bytes:
    return H("strike-slot-sig", slot, body, seat)

class StrikeBook:

    def __init__(self, P, roster, clock=time.monotonic, sleep=time.sleep, path: str | None = None):

        _on(P)
        self.P, self.roster, self.clock, self.sleep = P, roster, clock, sleep
        self.lock = threading.Lock()
        self.db = None
        self.requests: dict = {}
        self.last_req: dict = {}
        self.paid: dict = {}
        self.struck: dict = {}
        self.replaced: dict = {}
        self.rep_epoch: dict = {}
        self.rep_slot: dict = {}
        self.repe_slot: dict = {}
        self.struck_nodes: dict = {}
        self.hard: dict = {}
        self.drawn: dict = {}
        self.tolls: set = set()
        self.acct_reqs: dict = {}
        self.st: dict = {}
        self.op_slot: dict = {}
        self.answers: dict = {}
        roster.strike_book = self
        if path is not None:
            self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
            self.db.execute("PRAGMA journal_mode=WAL")
            self.db.execute("PRAGMA synchronous=FULL")
            self.db.execute("CREATE TABLE IF NOT EXISTS log (seq INTEGER PRIMARY KEY, kind TEXT NOT NULL, data TEXT NOT NULL)")
            self._replay()

    _KINDS = ("open", "rand", "void", "strike", "burned", "follow", "delivered")

    def _log(self, kind: str, d: dict) -> None:

        if self.db is None:
            return
        self.db.execute("BEGIN IMMEDIATE")
        try:
            self.db.execute("INSERT INTO log (kind, data) VALUES (?, ?)", (kind, json.dumps(d, sort_keys=True)))
            self.db.execute("COMMIT")
        except BaseException:
            self.db.execute("ROLLBACK")
            raise

    def _apply(self, kind: str, d: dict) -> None:

        x = bytes.fromhex
        if kind == "open":
            req = x(d["req"])
            self.last_req[d["node"]] = d["now"]
            if d.get("toll") is not None:
                self.tolls.add(d["toll"])
            if d.get("acct") is not None:
                self.acct_reqs.setdefault(d["acct"], []).append(d["now"])
            self.requests[req] = {"node": d["node"], "slot": x(d["slot"]), "place": d["place"], "epoch": d["epoch"],
                                  "rand": None, "voided": False, "done": False, "not_before": d["not_before"]}
        elif kind == "rand":
            r = self.requests[x(d["req"])]
            dk = _dkey(self.P, r["slot"], r["place"])
            self.drawn[dk] = self.drawn.get(dk, 0) + 1
            r["rand"] = x(d["rand"])
        elif kind == "void":
            self.requests[x(d["req"])]["voided"] = True
        elif kind == "delivered":
            self.requests[x(d["req"])]["voided"] = True
            self.answers[x(d["req"])] = d["answer"]
        elif kind == "strike":
            r = self.requests[x(d["req"])]
            body = x(d["body"])
            self.struck.setdefault(r["slot"], set()).add(r["place"])
            self.paid[r["slot"]] = body
            r["done"] = True
            r["burned"] = False
            self.replaced[r["node"]] = d["rep"]
            self.rep_slot[(r["slot"], r["node"])] = d["rep"]
            self.struck_nodes.setdefault(r["slot"], set()).add(r["node"])
            if d.get("st") is not None:
                self.st[r["slot"]] = x(d["st"])
                self.op_slot[x(d["spent"])] = r["slot"]
        elif kind == "follow":
            slot = x(d["slot"])
            self.paid[slot] = x(d["body"])
            self.st[slot] = x(d["st"])
        elif kind == "burned":
            r = self.requests[x(d["req"])]
            opened = d["opened"]
            if opened is not None:
                self.hard.setdefault(r["slot"], set()).add(opened)
            self.rep_epoch[r["node"]] = opened if opened is not None else d["current"]
            self.repe_slot[(r["slot"], r["node"])] = self.rep_epoch[r["node"]]
            r["burned"] = True
        else:
            raise Refused(f"strike: unknown log entry {kind!r}")

    def _do(self, kind: str, d: dict) -> None:
        self._log(kind, d)
        self._apply(kind, d)

    def _replay(self) -> None:
        for kind, data in self.db.execute("SELECT kind, data FROM log ORDER BY seq").fetchall():
            self._apply(kind, json.loads(data))
        for req, r in list(self.requests.items()):
            if r["done"] and not r.get("burned", True):
                self._finish_burn(req, recovering=True)

    def _finish_burn(self, req_id: bytes, recovering: bool = False) -> dict:

        r = self.requests[req_id]
        if recovering and r["node"] in self.roster.tombstoned:
            opened = next((e for e in range(r["epoch"] + 1, len(self.roster.epochs))
                           if r["node"] not in self.roster.epochs[e]), None)
            out = {"recovered": True, "opened": opened}
        elif _ss(self.P) and r["node"] in self.roster.tombstoned:
            out = {"seats_burned": 0, "burned": 0, "to_fund": 0, "opened": None, "already_burned": True}
            opened = None
        else:
            if getattr(self, "_crash_before_burn", False):
                raise RuntimeError("test: crash between the strike's log entry and its burn")
            out = burn(self.roster, [r["node"]], epoch=r["epoch"])
            opened = out.get("opened")
        with self.lock:
            self._do("burned", {"req": req_id.hex(), "opened": opened, "current": self.roster.current()})
        return out

    def close(self):
        if self.db is not None:
            self.db.close()
            self.db = None

    def open_request(self, node: str, slot: bytes, place: int) -> bytes:
        _on(self.P)
        if getattr(self.P, "strike_admit", False):
            raise Refused("strike: cases are admitted only from a certificate (open_cert_request, step 1'')")
        return self._open(node, slot, place)

    def open_cert_request(self, cert, node: str, place: int, toll: dict, tier: str = "signer") -> bytes:

        _on(self.P)
        if not getattr(self.P, "strike_admit", False):
            raise Refused("strike: Params.strike_admit is off")
        why = owner_auth_ok(self.P, cert)
        if why:
            raise Refused("strike: " + why)
        if stage1_applies(self.P, cert.body, self.roster):
            raise Refused("strike: stage one applies; a replacement could not sign it (F3)")
        head = cert.body["old_head"]
        if tier == "verifier":
            _von(self.P)
            why = sigs_ok(self.P, self.roster, cert)
            if why:
                raise Refused("strike: a verifier place is struck only for a certified body: " + why)
            vps = verifier_places(self.P, self.roster, head)
            j = place - self.P.m if type(place) is int else -1
            if not (0 <= j < len(vps) and (vps[j] == node or self._restands(head, vps[j], node))):
                raise Refused("strike: the node does not hold that verifier place of the head")
        elif tier != "signer":
            raise Refused("strike: no such tier")
        else:
            places = signer_places(self.P, self.roster, head)
            if not (type(place) is int and 0 <= place < len(places) and
                    (places[place] == node or self._restands(head, places[place], node, again=_rss(self.P)))):
                raise Refused("strike: the node does not hold that place of the head")
        if not (isinstance(toll, dict) and isinstance(toll.get("id"), str) and type(toll.get("amount")) is int):
            raise Refused("strike: no toll")
        if toll["amount"] < self.P.strike_toll:
            raise Refused("strike: toll too small")
        acct = head["account"] if isinstance(head["account"], str) else bytes(head["account"]).hex()
        return self._open(node, head_digest(head), place, toll=toll["id"], acct=acct)

    def _open(self, node: str, slot: bytes, place: int, toll: str | None = None, acct: str | None = None) -> bytes:
        with self.lock:
            now = self.clock()
            gone = node in self.roster.tombstoned
            if gone and not (_ss(self.P) and node in self.replaced):
                raise Refused("strike: node already burned")
            if gone and (slot, node) in self.rep_slot:
                raise Refused("strike: already struck in this slot")
            if _so(self.P):
                if node in self.struck_nodes.get(slot, ()):
                    raise Refused("strike: the seat is already struck in this slot (once)")
                for q in self.requests.values():
                    if q["node"] == node and q["slot"] == slot and not q["voided"] and not q["done"] and \
                            now < q["not_before"] + self.P.strike_gap:
                        raise Refused("strike: a request on this seat is already open in this slot (once)")
            last = self.last_req.get(node)
            if last is not None and now - last < self.P.strike_gap:
                raise Refused("strike: one step 2 per node per window (W)")
            if toll is not None and toll in self.tolls:
                raise Refused("strike: toll already spent")
            if acct is not None:
                recent = [t for t in self.acct_reqs.get(acct, ()) if now - t < self.P.strike_gap]
                if len(recent) >= self.P.strike_acct_cap:
                    raise Refused("strike: the account's case limit for this window is spent")
            e = self.roster.current()
            if gone:
                e = max(x for x in range(len(self.roster.epochs)) if node in self.roster.epochs[x])
                if getattr(self.roster, "key_rotation", False) and \
                        self.roster.age(e, self.roster.current()) > self.P.epoch_grace:
                    raise Refused("strike: the burned node's keys are past their two epochs")
            if node not in self.roster.epochs[e]:
                raise Refused("strike: no such node in the roster")
            req_id = H("strike-req", node, slot, place, e, len(self.requests), os.urandom(16))
            d = {"req": req_id.hex(), "node": node, "slot": slot.hex(), "place": place, "epoch": e,
                 "now": now, "not_before": now + self.P.strike_window}
            if toll is not None:
                d["toll"], d["acct"] = toll, acct
            self._do("open", d)
            return req_id

    def publish_randomness(self, req_id: bytes) -> bytes:

        r = self._req(req_id)
        with self.lock:
            if r["rand"] is not None:
                raise Refused("strike: randomness already published (W)")
            if self.drawn.get(_dkey(self.P, r["slot"], r["place"]), 0) >= tier_cap(self.P, is_ver(self.P, r["place"])):
                raise Refused("strike: the slot's cap is spent on requests already drawn (C, F2)")
            self._do("rand", {"req": req_id.hex(), "rand": os.urandom(32).hex()})
            return r["rand"]

    def draws_left(self, slot: bytes, verifier: bool = False) -> int:
        return tier_cap(self.P, verifier) - self.drawn.get(slot + b"\x01v" if verifier else slot, 0)

    def rep_seed(self, req_id: bytes) -> bytes:

        r = self._req(req_id)
        if r["rand"] is None:
            raise Refused("strike: no replacement before the roster's randomness (F2)")
        return H("strike-rep-seed", req_id, r["rand"])

    def draw(self, req_id: bytes) -> list:

        r = self._req(req_id)
        if r["rand"] is None:
            raise Refused("strike: no draw before the roster's randomness (W)")
        return self.roster.draw("strike-witness", H("strike-seed", req_id, r["rand"]), r["epoch"],
                                self.P.strike_draw, exclude={r["node"]})

    def answer(self, req_id: bytes, record, sig: bytes) -> bool:

        r = self._req(req_id)
        try:
            _vk(self.roster, r["epoch"], r["node"]).verify(alive_msg(req_id, r["node"], r["slot"], record), sig)
        except (BadSignatureError, ValueError, TypeError):
            raise Refused("strike: an answer not signed by the node does not count (A)")
        with self.lock:
            if r["done"]:
                raise Refused("strike: already struck")
            if not r["voided"]:
                self._do("void", {"req": req_id.hex()})
        return True

    def strike(self, req_id: bytes, body: bytes, testimony: dict) -> dict:

        r = self._req(req_id)
        return self._strike(req_id, body, testimony,
                            lambda: pick_plain(self.roster, self.rep_seed(req_id), set(self.taken(r["slot"])) | {r["node"]}))

    def _strike(self, req_id: bytes, body: bytes, testimony: dict, replacement: str, extra: dict | None = None,
                msg: bytes | None = None) -> dict:

        _on(self.P)
        r = self._req(req_id)
        if r["rand"] is None:
            raise Refused("strike: no draw before the roster's randomness (W)")
        if self.clock() < r["not_before"]:
            raise Refused("strike: the ping window is still open (F1)")
        if getattr(self.roster, "key_rotation", False) and \
                self.roster.age(r["epoch"], self.roster.current()) > self.P.epoch_grace:

            raise Refused("strike: the request's keys are past their two epochs; open the case again")
        drawn = set(self.draw(req_id))
        if msg is None:
            msg = no_answer_msg(req_id, r["node"], r["slot"])
        good = set()
        for seat, sig in testimony.items():
            if seat not in drawn:
                raise Refused("strike: a witness outside the draw (W)")
            try:
                _vk(self.roster, r["epoch"], seat).verify(msg, sig)
            except (BadSignatureError, ValueError, TypeError):
                raise Refused("strike: a bad witness signature")
            good.add(seat)
        if len(good) < self.P.strike_need:
            raise Refused(f"strike: {len(good)} 'no answer' of {self.P.strike_need} needed")
        if callable(replacement):
            replacement = replacement()
        with self.lock:
            if r["voided"]:
                raise Refused("strike: the node answered, signed (A)")
            if r["done"]:
                raise Refused("strike: already struck")
            slot, place = r["slot"], r["place"]
            if _so(self.P) and r["node"] in self.struck_nodes.get(slot, ()):
                raise Refused("strike: the seat is already struck in this slot (once)")
            have = self.paid.get(slot)
            if have is not None and have != body:
                raise Refused("strike: a second paid record in the slot names another body (O)")
            hit = self.struck.setdefault(slot, set())
            tier = {p for p in hit if is_ver(self.P, p) == is_ver(self.P, place)}
            if place not in hit and len(tier) >= tier_cap(self.P, is_ver(self.P, place)):
                raise Refused("strike: strike cap reached for the slot (C)")
            if replacement in self.roster.tombstoned or replacement == r["node"]:
                raise Refused("strike: replacement not a live seat")
            if extra and "st" in extra and self.st.get(slot) not in (None, bytes.fromhex(extra["st"])):
                raise Refused("strike: a second paid record in the slot names another statement (O)")

            dd = {}
            self._do("strike", {"req": req_id.hex(), "body": body.hex(), "rep": replacement, **(extra or {}), **dd})

        out = self._finish_burn(req_id)
        return {"node": r["node"], "slot": slot, "place": place, "paid": body, **out}

    def strike_head(self, req_id: bytes, head: dict, body: bytes, testimony: dict, extra: dict | None = None) -> dict:

        r = self._req(req_id)
        if r["slot"] != head_digest(head):
            raise Refused("strike: the request names another slot")
        if is_ver(self.P, r["place"]):
            raise Refused("strike: a verifier place is struck only by strike_accept (N3)")
        places = signer_places(self.P, self.roster, head)
        if not (type(r["place"]) is int and 0 <= r["place"] < len(places) and
                (places[r["place"]] == r["node"] or self._restands(head, places[r["place"]], r["node"], again=_rss(self.P)))):
            raise Refused("strike: the node does not hold that place of the head")
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, body, testimony,
                            lambda: pick_replacement(self.P, self.roster, head, r["node"], self.taken(r["slot"]),
                                                     self.rep_seed(req_id), epoch=frozen), extra)

    def strike_cert(self, req_id: bytes, cert, testimony: dict) -> dict:

        why = owner_auth_ok(self.P, cert)
        if why:
            raise Refused("strike: " + why)
        if stage1_applies(self.P, cert.body, self.roster):
            raise Refused("strike: stage one applies; a replacement could not sign it (F3)")
        return self.strike_head(req_id, cert.body["old_head"], cert.digest(), testimony)

    def strike_accept(self, req_id: bytes, cert, testimony: dict) -> dict:

        _von(self.P)
        r = self._req(req_id)
        head = cert.body["old_head"]
        if r["slot"] != head_digest(head):
            raise Refused("strike: the request names another slot")
        if not is_ver(self.P, r["place"]):
            raise Refused("strike: the request names a signer place; use strike_head or strike_cert")
        vps = verifier_places(self.P, self.roster, head)
        j = r["place"] - self.P.m
        if not (0 <= j < len(vps) and (vps[j] == r["node"] or self._restands(head, vps[j], r["node"]))):
            raise Refused("strike: the node does not hold that verifier place of the head")
        why = owner_auth_ok(self.P, cert)
        if why:
            raise Refused("strike: " + why)
        if stage1_applies(self.P, cert.body, self.roster):
            raise Refused("strike: stage one applies; a replacement could not accept it (F3)")
        why = sigs_ok(self.P, self.roster, cert)
        if why:
            raise Refused("strike: a verifier place is struck only for a certified body: " + why)
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, cert.digest(), testimony,
                            lambda: pick_replacement(self.P, self.roster, head, r["node"], self.taken(r["slot"]),
                                                     self.rep_seed(req_id), epoch=frozen))

    def _vouch_case(self, fold, consumer: str, binding: bytes) -> tuple:

        from .core import addressed_to, credit_nullifier, recipient_auth_ok
        P = self.P
        if not getattr(P, "strike_vouch", False):
            raise Refused("strike: Params.strike_vouch is off")
        try:
            cert = fold["cert_obj"]
            why = sigs_ok(P, self.roster, cert) or owner_auth_ok(P, cert)
            if why:
                raise Refused("strike: the credit does not hold: " + why)
            nul = credit_nullifier(cert, fold["out"], P)
            if not addressed_to(P, cert.body["outputs"][fold["out"]], consumer, fold):
                raise Refused("strike: the credit is not addressed to this account")
            why = recipient_auth_ok(P, fold, nul, consumer, binding)
        except (KeyError, TypeError, AttributeError, IndexError) as e:
            raise Refused(f"strike: no such use of a credit ({type(e).__name__})")
        if why:
            raise Refused("strike: " + why)
        return cert.spent_head(), nul

    def open_vouch_request(self, fold, consumer: str, binding: bytes, node: str, place: int, toll: dict | None = None) -> bytes:

        _on(self.P)
        head, nul = self._vouch_case(fold, consumer, binding)
        self._place_ok(head, node, place, False)
        return self._open_case(node, use_slot_key(nul, consumer), place, toll, consumer)

    def strike_vouch(self, req_id: bytes, fold, consumer: str, binding: bytes, testimony: dict) -> dict:

        _on(self.P)
        r = self._req(req_id)
        head, nul = self._vouch_case(fold, consumer, binding)
        slot = use_slot_key(nul, consumer)
        if r["slot"] != slot:
            raise Refused("strike: the request names another slot")
        self._place_ok(head, r["node"], r["place"], False)
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, binding, testimony,
                            lambda: pick_replacement(self.P, self.roster, head, r["node"], self.taken(slot),
                                                     self.rep_seed(req_id), epoch=frozen))

    def _wire_case(self, fold, consumer: str, binding: bytes) -> tuple:

        from .core import consortium_check, recipient_auth_ok, wire_nullifier
        P = self.P
        _von(P)
        if not getattr(P, "strike_wire", False):
            raise Refused("strike: Params.strike_wire is off")
        try:
            w = fold["wire"]
            why = consortium_check(self.roster, w, fold["quorum"])
            if why:
                raise Refused("strike: the wire does not hold: " + why)
            if w["payee"] != consumer:
                raise Refused("strike: the wire is not addressed to this account")
            nul = wire_nullifier(w)
            why = recipient_auth_ok(P, fold, nul, consumer, binding)
        except (KeyError, TypeError, AttributeError) as e:
            raise Refused(f"strike: no such fold of a wire ({type(e).__name__})")
        if why:
            raise Refused("strike: " + why)
        return w, nul

    def _wire_place_ok(self, w: dict, node: str, place) -> list:

        from .core import wire_verifier_places
        ver = wire_verifier_places(self.P, self.roster, w)
        j = place - self.P.m if type(place) is int else -1
        if not (is_ver(self.P, place) and 0 <= j < len(ver) and ver[j] == node):
            raise Refused("strike: the node does not hold that verifier place of the wire")
        return ver

    def open_wire_request(self, fold, consumer: str, binding: bytes, node: str, place: int, toll: dict | None = None) -> bytes:

        from .core import strike_wire_slot
        w, nul = self._wire_case(fold, consumer, binding)
        self._wire_place_ok(w, node, place)
        return self._open_case(node, strike_wire_slot(nul), place, toll, consumer)

    def strike_wire(self, req_id: bytes, fold, consumer: str, binding: bytes, testimony: dict) -> dict:

        from .core import strike_wire_slot
        r = self._req(req_id)
        w, nul = self._wire_case(fold, consumer, binding)
        slot = strike_wire_slot(nul)
        if r["slot"] != slot:
            raise Refused("strike: the request names another slot")
        ver = self._wire_place_ok(w, r["node"], r["place"])
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, binding, testimony,
                            lambda: pick_wire_replacement(self.P, self.roster, slot, ver, r["node"], self.taken(slot),
                                                          self.rep_seed(req_id), epoch=frozen))

    def _open_case(self, node, slot, place, toll, acct) -> bytes:

        if not getattr(self.P, "strike_admit", False):
            return self._open(node, slot, place)
        if not (isinstance(toll, dict) and isinstance(toll.get("id"), str) and type(toll.get("amount")) is int):
            raise Refused("strike: no toll")
        if toll["amount"] < self.P.strike_toll:
            raise Refused("strike: toll too small")
        return self._open(node, slot, place, toll=toll["id"], acct=acct)

    def _ring_case(self, ring: dict, bodies: list, proofs: list, i: int, prev) -> tuple:

        from . import ring as rg
        from .core import ring_prev_ok
        try:
            if type(i) is not int or not 0 <= i < len(bodies):
                raise Refused("strike: no such wire in the ring")
            why = rg.check_ring(self.P, ring, bodies, proofs, self.roster.current(), age=self.roster.age)
            if why:
                raise Refused("strike: the ring does not hold: " + why)
            old = bodies[i]["old_head"]
            why = ring_prev_ok(self.P, self.roster, old, prev)
            if why:
                raise Refused("strike: " + why)
            return old, rg.ring_digest(ring, bodies)
        except Refused:
            raise
        except (KeyError, TypeError, ValueError, IndexError, AttributeError) as e:
            raise Refused(f"strike: malformed ring ({type(e).__name__})")

    def open_ring_request(self, ring: dict, bodies: list, proofs: list, i: int, prev, node: str, place: int,
                          toll: dict) -> bytes:

        _on(self.P)
        if not getattr(self.P, "strike_admit", False):
            raise Refused("strike: Params.strike_admit is off")
        head, _dg = self._ring_case(ring, bodies, proofs, i, prev)
        places = signer_places(self.P, self.roster, head)
        if not (type(place) is int and 0 <= place < len(places) and places[place] == node):
            raise Refused("strike: the node does not hold that place of the head")
        if not (isinstance(toll, dict) and isinstance(toll.get("id"), str) and type(toll.get("amount")) is int):
            raise Refused("strike: no toll")
        if toll["amount"] < self.P.strike_toll:
            raise Refused("strike: toll too small")
        acct = head["account"] if isinstance(head["account"], str) else bytes(head["account"]).hex()
        return self._open(node, head_digest(head), place, toll=toll["id"], acct=acct)

    def strike_ring(self, req_id: bytes, ring: dict, bodies: list, proofs: list, i: int, prev, testimony: dict) -> dict:

        head, dg = self._ring_case(ring, bodies, proofs, i, prev)
        return self.strike_head(req_id, head, dg, testimony)

    def _lapse_case(self, pw: dict, auth, prev) -> tuple:

        from . import ring as rg
        from .core import owner_sig_ok, ring_prev_ok
        P = self.P
        if not (getattr(P, "strike_lapse", False) and getattr(P, "ring_settle", False)):
            raise Refused("strike: Params.strike_lapse is off")
        try:
            head = pw["head"]
            if not isinstance(head, dict) or head.get("account") != pw["account"] or head.get("index") != pw["index"]:
                raise Refused("strike: the lapse must name the wire's head")
            now = self.roster.current()
            why = rg.wire_key_ok(P, pw, now)
            if why:
                raise Refused("strike: " + why)
            if not type(pw["deadline"]) is int or not rg.past_deadline(P, pw, now, self.roster.age):
                raise Refused("strike: the wire has not passed its deadline")
            why = owner_sig_ok(auth, rg.lapse_auth_msg(pw), pw["account"]) if isinstance(auth, dict) else "sig"
            if why:
                raise Refused("strike: the lapse is not asked by the account's owner")
            why = ring_prev_ok(P, self.roster, head, prev)
            if why:
                raise Refused("strike: " + why)
            return head, rg.lapse_digest(rg.wire_fields(pw))
        except Refused:
            raise
        except (KeyError, TypeError, ValueError, IndexError, AttributeError) as e:
            raise Refused(f"strike: malformed lapse ({type(e).__name__})")

    def open_lapse_request(self, pw: dict, auth, prev, node: str, place: int, toll: dict | None = None) -> bytes:

        _on(self.P)
        head, _dg = self._lapse_case(pw, auth, prev)
        self._place_ok(head, node, place, False)
        return self._open_case(node, head_digest(head), place, toll, head["account"])

    def strike_lapse(self, req_id: bytes, pw: dict, auth, prev, testimony: dict) -> dict:

        head, dg = self._lapse_case(pw, auth, prev)
        return self.strike_head(req_id, head, dg, testimony)

    def _onepass_case(self, ask: bytes, link: bytes, verifier: bool = False) -> dict:

        from . import onepass as op
        V = op.View(self.P, self.roster)
        try:
            if not isinstance(ask, (bytes, bytearray)) or not isinstance(link, (bytes, bytearray)):
                raise Refused("strike: no request")
            if verifier:
                return op.read_accept(V, bytes(ask), bytes(link))
            return op.read_request(V, bytes(ask), bytes(link), "sign")
        except Refused as e:
            raise Refused("strike: the payment does not hold: " + str(getattr(e, "why", e)))
        except op.BAD as e:
            raise Refused(f"strike: the payment does not hold ({type(e).__name__})")

    def onepass_slot(self, ask: bytes, link: bytes) -> tuple:

        old = self._onepass_case(ask, link)["body"]["old_head"]
        return old, head_digest(old)

    def open_onepass_request(self, ask: bytes, link: bytes, node: str, place: int, toll: dict,
                             tier: str = "signer") -> bytes:

        _on(self.P)
        if not getattr(self.P, "strike_admit", False):
            raise Refused("strike: Params.strike_admit is off")
        if tier not in ("signer", "verifier"):
            raise Refused("strike: no such tier")
        if tier == "verifier":
            _von(self.P)
        head = self._onepass_case(ask, link, tier == "verifier")["body"]["old_head"]
        self._place_ok(head, node, place, tier == "verifier")
        if not (isinstance(toll, dict) and isinstance(toll.get("id"), str) and type(toll.get("amount")) is int):
            raise Refused("strike: no toll")
        if toll["amount"] < self.P.strike_toll:
            raise Refused("strike: toll too small")
        return self._open(node, head_digest(head), place, toll=toll["id"], acct=head["account"])

    def strike_onepass(self, req_id: bytes, ask: bytes, link: bytes, testimony: dict) -> dict:

        from . import onepass as op
        d = self._onepass_case(ask, link)
        old = d["body"]["old_head"]
        return self.strike_head(req_id, old, d["bd"], testimony,
                                {"st": d["st"].hex(), "spent": op.spent(op.ref_of(old)).hex()})

    def strike_onepass_accept(self, req_id: bytes, acc: bytes, link: bytes, testimony: dict) -> dict:

        from . import onepass as op
        _von(self.P)
        r = self._req(req_id)
        d = self._onepass_case(acc, link, True)
        old = d["body"]["old_head"]
        if r["slot"] != head_digest(old):
            raise Refused("strike: the request names another slot")
        self._place_ok(old, r["node"], r["place"], True)
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, d["bd"], testimony,
                            lambda: pick_replacement(self.P, self.roster, old, r["node"], self.taken(r["slot"]),
                                                     self.rep_seed(req_id), epoch=frozen),
                            {"st": d["st"].hex(), "spent": op.spent(op.ref_of(old)).hex()})

    def _onepass_use_case(self, ask: bytes, link: bytes) -> dict:

        d = self._onepass_case(ask, link)
        if d["credit"] is None:
            raise Refused("strike: this payment uses no credit")
        return d

    def open_onepass_use(self, ask: bytes, link: bytes, node: str, place: int, toll: dict) -> bytes:

        _on(self.P)
        if not getattr(self.P, "strike_admit", False):
            raise Refused("strike: Params.strike_admit is off")
        d = self._onepass_use_case(ask, link)
        cr, acc = d["credit"], d["body"]["old_head"]["account"]
        if is_ver(self.P, place):
            _von(self.P)
        self._place_ok(cr["ref"], node, place, is_ver(self.P, place))
        if not (isinstance(toll, dict) and isinstance(toll.get("id"), str) and type(toll.get("amount")) is int):
            raise Refused("strike: no toll")
        if toll["amount"] < self.P.strike_toll:
            raise Refused("strike: toll too small")
        return self._open(node, use_slot_key(cr["nul"], acc), place, toll=toll["id"], acct=acc)

    def strike_onepass_use(self, req_id: bytes, ask: bytes, link: bytes, testimony: dict) -> dict:

        from . import onepass as op
        r = self._req(req_id)
        d = self._onepass_use_case(ask, link)
        cr, acc = d["credit"], d["body"]["old_head"]["account"]
        slot = use_slot_key(cr["nul"], acc)
        if r["slot"] != slot:
            raise Refused("strike: the request names another slot")
        self._place_ok(cr["ref"], r["node"], r["place"], is_ver(self.P, r["place"]))
        if is_ver(self.P, r["place"]):
            _von(self.P)
        frozen = r["epoch"] if getattr(self.P, "strike_admit", False) else None
        return self._strike(req_id, d["binding"], testimony,
                            lambda: pick_replacement(self.P, self.roster, cr["ref"], r["node"], self.taken(slot),
                                                     self.rep_seed(req_id), epoch=frozen),
                            {"st": op.use_of(d).hex(), "spent": slot.hex()})

    def follow_onepass_use(self, ask: bytes, link: bytes) -> dict:

        from . import onepass as op
        _on(self.P)
        d = self._onepass_use_case(ask, link)
        slot = use_slot_key(d["credit"]["nul"], d["body"]["old_head"]["account"])
        with self.lock:
            have = self.paid.get(slot)
            if have is None or self.op_slot.get(slot) != slot:
                raise Refused("strike: no use slot recorded for this credit")
            if have == d["binding"]:
                return {"slot": slot, "paid": have}
            if have not in [g["binding"] for g in d["path"]]:
                raise Refused("strike: the recorded payment is not shown given up in this request's path (O)")
            self._do("follow", {"slot": slot.hex(), "body": d["binding"].hex(), "st": op.use_of(d).hex()})
        return {"slot": slot, "paid": d["binding"]}

    def _place_ok(self, head: dict, node: str, place, verifier: bool) -> None:

        if verifier:
            vps = verifier_places(self.P, self.roster, head)
            j = place - self.P.m if type(place) is int else -1
            if not (is_ver(self.P, place) and 0 <= j < len(vps) and vps[j] == node):
                raise Refused("strike: the node does not hold that verifier place of the head")
        else:
            places = signer_places(self.P, self.roster, head)
            if not (type(place) is int and 0 <= place < len(places) and places[place] == node):
                raise Refused("strike: the node does not hold that place of the head")

    def _restands(self, head: dict, x: str, node: str, again: "bool | None" = None) -> bool:

        again = _rs(self.P) if again is None else again
        if not again or node == x:
            return False
        links = rep_links(self.P, self, head_digest(head), x, again=True)
        return bool(links) and links[-1][0] == node

    def taken(self, slot: bytes) -> set:
        return {self.rep(slot, x) for x in self.struck_nodes.get(slot, ())}

    def may_replace_sign(self, node: str, replacement: str, slot: bytes, body: bytes) -> None:

        if self.rep(slot, node) != replacement:
            raise Refused("strike: not this node's replacement (R)")
        if node not in self.struck_nodes.get(slot, ()):
            raise Refused("strike: this node's place was not struck in this slot (R)")
        have = self.paid.get(slot)
        if have is None:
            raise Refused("strike: replacement signs nothing in a slot not recorded (R)")
        if have != body:
            raise Refused("strike: replacement signs only the recorded body (R)")

    def rep(self, slot: bytes, node: str):

        if _ss(self.P):
            return self.rep_slot.get((bytes(slot), node))
        return self.replaced.get(node)

    def repe(self, slot: bytes, node: str, default=None):

        if _ss(self.P):
            return self.repe_slot.get((bytes(slot), node), default)
        return self.rep_epoch.get(node, default)

    def _req(self, req_id):
        r = self.requests.get(req_id)
        if r is None:
            raise Refused("strike: no such request")
        return r

class Holder:

    def __init__(self, P, seat: str, sk: SigningKey, path: str, book: StrikeBook | None = None):
        self.P, self.seat, self.sk, self.book = P, seat, sk, book
        self.db = sqlite3.connect(path, isolation_level=None, check_same_thread=False)
        self.db.execute("PRAGMA synchronous=FULL")
        self.db.execute("CREATE TABLE IF NOT EXISTS signed (slot BLOB PRIMARY KEY, body BLOB NOT NULL)")
        self.lock = threading.Lock()

    def record(self, slot: bytes):
        row = self.db.execute("SELECT body FROM signed WHERE slot=?", (slot,)).fetchone()
        return row[0] if row else None

    def sign(self, slot: bytes, body: bytes, for_node: str | None = None) -> bytes:

        with self.lock:
            if for_node is not None:
                _on(self.P)
                if self.book is None:
                    raise Refused("strike: a replacement needs the roster's record (R)")
                self.book.may_replace_sign(for_node, self.seat, slot, body)
            have = self.record(slot)
            if have is not None and have != body:
                raise Refused("strike: already signed another body in this slot (D)")
            if have is None:
                self.db.execute("INSERT INTO signed (slot, body) VALUES (?, ?)", (slot, body))
            return self.sk.sign(sign_msg(slot, body, self.seat)).signature

    def alive(self, req_id: bytes, slot: bytes) -> bytes:

        return self.sk.sign(alive_msg(req_id, self.seat, slot, self.record(slot))).signature

    def close(self):
        self.db.close()

def pick_replacement(P, roster, head: dict, node: str, taken, seed: bytes, epoch: int | None = None) -> str:

    e = roster.current() if epoch is None else epoch
    lot = e if getattr(P, "seat_lot", False) else None
    if getattr(P, "seed_strike", False):
        from .core import verifier_places
        held = set(signer_places(P, roster, head)) | set(verifier_places(P, roster, head))
    else:
        held = set(roster.draw("signers", core_seed(P, head, roster), head["epoch"], P.m + P.v,
                               lot_before=core_lot(P, roster, head)))
    skip = held | set(roster.tombstoned) | set(taken) | {node}

    for s in roster.draw_iter("strike-replace", H("strike-rep", head_digest(head), node, seed), e, lot_before=lot):
        if s not in skip:
            return s
    raise Refused("strike: no live seat left to replace the node")

def pick_wire_replacement(P, roster, slot: bytes, ver, node: str, taken, seed: bytes, epoch: int | None = None) -> str:

    e = roster.current() if epoch is None else epoch
    lot = e if getattr(P, "seat_lot", False) else None
    skip = set(ver) | set(roster.tombstoned) | set(taken) | {node}
    for s in roster.draw_iter("strike-replace", H("strike-rep-wire", slot, node, seed), e, lot_before=lot):
        if s not in skip:
            return s
    raise Refused("strike: no live seat left to replace the node")

def pick_plain(roster, seed: bytes, skip) -> str:

    e = roster.current()
    skip = set(skip) | set(roster.tombstoned)
    for s in roster.draw_iter("strike-replace", H("strike-rep-plain", seed), e):
        if s not in skip:
            return s
    raise Refused("strike: no live seat left to replace the node")

def core_seed(P, head, roster=None):
    from .core import head_seed
    return head_seed(P, head, roster)

def core_lot(P, roster, head):
    from .core import lot_bound
    return lot_bound(P, roster, head)

def replaced_places(P, roster, cert, places) -> list:

    book = getattr(roster, "strike_book", None)
    if not getattr(P, "strike", False) or book is None:
        return []
    slot, bd = head_digest(cert.body["old_head"]), cert.digest()
    if book.paid.get(slot) != bd:
        return []
    if _rss(P):
        return sorted(signer_links(P, roster, cert, places))
    checks, owner = Checks(), {}
    for x in places:
        if x not in book.struck_nodes.get(slot, ()):
            continue
        y = book.rep(slot, x)
        s = cert.sigs.get(y) if y is not None else None
        if y in places or not isinstance(s, dict) or type(s.get("serial")) is not int or not isinstance(s.get("sig"), str):
            continue
        vk = roster.key(book.repe(slot, x, roster.current()), y)
        try:
            if vk is None:
                continue
            checks.add(y, vk, *seat_signed(bd, y, s["serial"], bytes.fromhex(s["sig"])))
            owner[y] = x
        except (BadSignatureError, ValueError, TypeError):
            pass
    return sorted(owner[y] for y in checks.valid() if y in owner)

def signer_links(P, roster, cert, places) -> dict:

    book = getattr(roster, "strike_book", None)
    if not (getattr(P, "strike", False) and _rss(P)) or book is None:
        return {}
    slot, bd = head_digest(cert.body["old_head"]), cert.digest()
    if book.paid.get(slot) != bd:
        return {}
    held, out = set(places), {}
    for x in places:
        for y, e in rep_links(P, book, slot, x, again=True):
            s = cert.sigs.get(y)
            if y in held or not isinstance(s, dict) or type(s.get("serial")) is not int or \
                    not isinstance(s.get("sig"), str):
                continue
            e = e if e is not None else roster.current()
            vk = roster.key(e, y)
            if vk is None:
                continue
            try:
                vk.verify(*seat_signed(bd, y, s["serial"], bytes.fromhex(s["sig"])))
            except (BadSignatureError, ValueError, TypeError):
                continue
            out[x] = (y, e)
            break
    return out

def ring_replaced(P, roster, old: dict, dg: bytes, sd: bytes, places, sigs: dict) -> list:

    book = getattr(roster, "strike_book", None)
    if not getattr(P, "strike", False) or book is None or not isinstance(sigs, dict):
        return []
    slot = head_digest(old)
    if book.paid.get(slot) != dg:
        return []
    checks, owner = Checks(), {}
    for x in places:
        if x not in book.struck_nodes.get(slot, ()):
            continue
        y = book.rep(slot, x)
        s = sigs.get(y) if y is not None else None
        if y in places or not isinstance(s, dict) or type(s.get("serial")) is not int or not isinstance(s.get("sig"), str):
            continue
        vk = roster.key(book.repe(slot, x, roster.current()), y)
        try:
            if vk is None:
                continue
            checks.add(y, vk, *seat_signed(sd, y, s["serial"], bytes.fromhex(s["sig"])))
            owner[y] = x
        except (BadSignatureError, ValueError, TypeError):
            pass
    return sorted(owner[y] for y in checks.valid() if y in owner)

def fill_ring(net, book: StrikeBook, ring: dict, bodies: list, proofs: list, i: int, prev, sigs: dict) -> dict:

    _on(book.P)
    old = bodies[i]["old_head"]
    slot, out = head_digest(old), {}
    for node in signer_places(book.P, book.roster, old):
        rep = book.rep(slot, node)
        if rep is None or node not in book.struck_nodes.get(slot, ()) or rep in sigs:
            continue
        try:
            sigs[rep] = net.checkers[rep].sign_ring(ring, bodies, proofs, i, prev=prev, for_node=node)
        except (Silent, Refused, KeyError):
            continue
        out[node] = rep
    return out

def replaced_acceptors(P, roster, cert) -> list:

    book = getattr(roster, "strike_book", None)
    if not (getattr(P, "strike", False) and getattr(P, "strike_verifier", False)) or book is None:
        return []
    head = cert.spent_head()
    slot, bd = head_digest(head), cert.digest()
    if book.paid.get(slot) != bd:
        return []
    if _rs(P):
        return sorted(acceptor_links(P, roster, cert))
    vps = verifier_places(P, roster, head)
    held = set(vps) | set(signer_places(P, roster, head))
    acc = cert.accept if isinstance(cert.accept, dict) else {}
    checks, owner = Checks(), {}
    for x in vps:
        if x not in book.struck_nodes.get(slot, ()):
            continue
        y = book.rep(slot, x)
        sig = acc.get(y) if y is not None else None
        if y in held or not isinstance(sig, str):
            continue
        vk = roster.key(book.repe(slot, x, roster.current()), y)
        try:
            if vk is None:
                continue
            checks.add(y, vk, *acc_pair(P, roster, cert.body, bd, sig))
            owner[y] = x
        except (BadSignatureError, ValueError, TypeError):
            pass
    return sorted(owner[y] for y in checks.valid() if y in owner)

def acceptor_links(P, roster, cert) -> dict:

    book = getattr(roster, "strike_book", None)
    if not (getattr(P, "strike", False) and getattr(P, "strike_verifier", False) and _rs(P)) or book is None:
        return {}
    head = cert.spent_head()
    slot, bd = head_digest(head), cert.digest()
    if book.paid.get(slot) != bd:
        return {}
    vps = verifier_places(P, roster, head)
    held = set(vps) | set(signer_places(P, roster, head))
    acc = cert.accept if isinstance(cert.accept, dict) else {}
    out = {}
    for x in vps:
        for y, e in rep_links(P, book, slot, x):
            sig = acc.get(y)
            if y in held or not isinstance(sig, str):
                continue
            vk = roster.key(e if e is not None else roster.current(), y)
            if vk is None:
                continue
            try:
                vk.verify(*acc_pair(P, roster, cert.body, bd, sig))
            except (BadSignatureError, ValueError, TypeError):
                continue
            out[x] = (y, e if e is not None else roster.current())
            break
    return out

SILENT = ("silent", "lie_skip", "forge_skip", "malformed_skip", "nested_skip")

def req_key(checker, epoch):

    return checker._sk(epoch) if hasattr(checker, "_sk") else checker.sk

def node_alive(checker, req_id: bytes, head: dict, slot: bytes | None = None, epoch: int | None = None):

    if checker.behavior in SILENT:
        raise Silent(checker.seat)
    sk = checker.sk if epoch is None else req_key(checker, epoch)
    if slot is not None:
        return None, sk.sign(alive_msg(req_id, checker.seat, slot, None)).signature
    row = checker.mem.lookup(H("claim", head["account"], head["index"]))
    rec = None if row is None else row[0]
    return rec, sk.sign(alive_msg(req_id, checker.seat, head_digest(head), rec)).signature

def witness(net, book: StrikeBook, seat: str, req_id: bytes, head: dict) -> bytes:

    r = book._req(req_id)
    w = net.checkers[seat]
    if w.behavior in SILENT:
        raise Silent(seat)
    msg = no_answer_msg(req_id, r["node"], r["slot"])
    sk = req_key(w, r["epoch"])
    if w.behavior == "rotten":
        return sk.sign(msg).signature
    if book.clock() < r["not_before"]:
        raise Refused("strike: too early to testify; the ping window is still open (F1)")
    try:
        rec, sig = node_alive(net.checkers[r["node"]], req_id, head, None if r["slot"] == head_digest(head) else r["slot"],
                              epoch=r["epoch"])
    except Silent:
        return sk.sign(msg).signature
    book.answer(req_id, rec, sig)
    raise Refused("strike: the node answered (A)")

def _testify(wallet, book: StrikeBook, req: bytes, head: dict, cert) -> dict:

    testimony = {}
    for w in book.draw(req):
        try:
            testimony[w] = witness(wallet.net, book, w, req, head)
        except Silent:
            pass
        except Refused:
            break
    return testimony

def fill(wallet, book: StrikeBook, cert) -> dict:

    P, R = wallet.P, wallet.roster
    _on(P)
    head = cert.body["old_head"]
    slot, places = head_digest(head), signer_places(P, R, head)
    for s in places:
        if s in cert.sigs or s in cert.skips:
            continue
        try:
            a = wallet.net.checkers[s].sign(Certificate(cert.body, dict(cert.sigs), list(cert.skips), cert.prev,
                                                        cert.folds, cert.accept, cert.owner, cert.releases))
            if entry_valid(P, R, cert, s, a):
                cert.sigs[s] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
                continue
        except (Silent, Refused):
            pass
        cert.skips.append(s)
    out, again = {}, _rss(P)

    def last_standing(node):

        if again:
            links = rep_links(P, book, slot, node, again=True)
            if not links or any(y in cert.sigs for y, _ in links):
                return None
            return links[-1][0]
        rep = book.rep(slot, node)
        if rep is None or node not in book.struck_nodes.get(slot, ()) or rep in cert.sigs:
            return None
        return rep

    for node in places:
        rep = last_standing(node)
        if rep is None:
            continue
        try:
            a = wallet.net.checkers[rep].sign(Certificate(cert.body, dict(cert.sigs), list(cert.skips), cert.prev,
                                                          cert.folds, cert.accept, cert.owner, cert.releases),
                                              for_node=node)
        except (Silent, Refused, KeyError):
            continue
        cert.sigs[rep] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
        out[node] = rep

    def short():
        return P.n - len(valid_signers(P, R, cert, places))

    if stage1_applies(P, cert.body, R):
        return out
    def open_one(node):

        who = node
        if again and node in book.struck_nodes.get(slot, ()):
            if last_standing(node) is None:
                return None
            who = sig_target(P, book, slot, node)
        try:
            if getattr(P, "strike_admit", False):
                return who, book.open_cert_request(cert, who, places.index(node), wallet_toll(wallet))
            return who, book.open_request(who, slot, places.index(node))
        except Refused:
            return None

    def settle(node, who, req):

        try:
            book.publish_randomness(req)
        except Refused:
            return "stop"
        testimony = _testify(wallet, book, req, head, cert)
        if req in book.answers:
            cert.sigs[who] = dict(book.answers[req])
            if who in cert.skips:
                cert.skips.remove(who)
            return "done"
        if book.requests[req]["voided"] or len(testimony) < P.strike_need:
            return "done"
        try:
            book.strike_cert(req, cert, testimony)
        except Refused:
            raise
        rep = sig_target(P, book, slot, node) if again else book.rep(slot, node)
        try:
            a = wallet.net.checkers[rep].sign(Certificate(cert.body, dict(cert.sigs), list(cert.skips), cert.prev,
                                                          cert.folds, cert.accept, cert.owner, cert.releases),
                                              for_node=node)
        except (Silent, Refused):
            return "again" if again else "done"
        cert.sigs[rep] = {"serial": a["serial"], "sig": one_hex(a["sig"])}
        out[node] = rep
        return "done"

    queue = [s for s in places if s in cert.skips and s not in cert.sigs]
    if getattr(P, "signer_together", False):

        while queue and 0 < short() <= book.draws_left(slot):
            batch, k = [], short()
            while queue and len(batch) < k:
                node = queue.pop(0)
                o = open_one(node)
                if o is not None:
                    batch.append((node, *o))
            if not batch:
                break
            wait = max(book.requests[r]["not_before"] for _, _, r in batch) - book.clock()
            if wait > 0:
                book.sleep(wait)
            stop = False
            for node, who, req in batch:
                if short() <= 0:
                    break
                r = settle(node, who, req)
                if r == "stop":
                    stop = True
                    break
                if r == "again":
                    queue.append(node)
            if stop:
                break
    while queue and not getattr(P, "signer_together", False):
        node = queue.pop(0)
        if short() <= 0 or short() > book.draws_left(slot):
            break

        o = open_one(node)
        if o is None:
            continue
        who, req = o
        wait = book.requests[req]["not_before"] - book.clock()
        if wait > 0:
            book.sleep(wait)
        r = settle(node, who, req)
        if r == "stop":
            break
        if r == "again":
            queue.append(node)
    return out

def fill_accept(wallet, book: StrikeBook, cert) -> dict:

    from .core import acceptance_ok, check_epoch
    P, R = wallet.P, wallet.roster
    _von(P)
    head = cert.spent_head()
    slot, vps, bd = head_digest(head), verifier_places(P, R, head), cert.digest()
    e, msg = check_epoch(P, R, head), accept_msg(bd)
    got = dict(cert.accept) if isinstance(cert.accept, dict) else {}
    silent = []
    for s in vps:
        if s in got:
            continue
        try:
            a = wallet.net.checkers[s].accept(cert)
            R.key(e, s).verify(*acc_pair(P, R, cert.body, bd, a["sig"]))
            got[s] = one_hex(a["sig"])
        except (Silent, Refused, BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
            silent.append(s)
    cert.accept = got
    out = {}

    def ask(node):
        if _rs(P):
            links = rep_links(P, book, slot, node)
            if not links or links[-1][0] in got:
                return
            rep, re_ = links[-1]
            try:
                a = wallet.net.checkers[rep].accept(cert, for_node=node)
                R.key(re_, rep).verify(*acc_pair(P, R, cert.body, bd, a["sig"]))
            except (Silent, Refused, BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
                return
            got[rep] = one_hex(a["sig"])
            out[node] = rep
            return
        rep = book.rep(slot, node)
        if rep is None or node not in book.struck_nodes.get(slot, ()) or rep in got:
            return
        try:
            a = wallet.net.checkers[rep].accept(cert, for_node=node)
            R.key(book.repe(slot, node), rep).verify(*acc_pair(P, R, cert.body, bd, a["sig"]))
        except (Silent, Refused, BadSignatureError, ValueError, TypeError, KeyError, AttributeError):
            return
        got[rep] = one_hex(a["sig"])
        out[node] = rep

    def again(node, req):

        return _rs(P) and node not in out and book.requests[req].get("done") and \
            ver_target(P, book, slot, node) not in got

    for node in silent:
        ask(node)

    def short():
        valid = {s for s in vps if s in got}
        return P.u - len(valid | set(replaced_acceptors(P, R, cert)))

    def open_one(node):
        place = P.m + vps.index(node)
        who = ver_target(P, book, slot, node)
        try:
            if getattr(P, "strike_admit", False):
                return book.open_cert_request(cert, who, place, wallet_toll(wallet), tier="verifier")
            return book.open_request(who, slot, place)
        except Refused:
            return None

    def settle(node, req):

        try:
            book.publish_randomness(req)
        except Refused:
            return False
        testimony = _testify(wallet, book, req, head, cert)
        if req in book.answers:
            got[book.requests[req]["node"] if _rs(P) else node] = book.answers[req]["sig"]
            return True
        if book.requests[req]["voided"] or len(testimony) < P.strike_need:
            return True
        try:
            book.strike_accept(req, cert, testimony)
        except Refused:
            raise
        ask(node)
        return True

    if not stage1_applies(P, cert.body, R) and getattr(P, "strike_together", False):
        left = list(silent)
        while left and 0 < short() <= book.draws_left(slot, verifier=True):
            batch, k = [], short()
            while left and len(batch) < k:
                node = left.pop(0)
                req = open_one(node)
                if req is not None:
                    batch.append((node, req))
            if not batch:
                break
            wait = max(book.requests[r]["not_before"] for _, r in batch) - book.clock()
            if wait > 0:
                book.sleep(wait)
            stop = False
            for node, req in batch:
                if short() <= 0:
                    break
                if not settle(node, req):
                    stop = True
                    break
                if again(node, req):
                    left.append(node)
            if stop:
                break
    elif not stage1_applies(P, cert.body, R):
        queue = list(silent)
        while queue:
            node = queue.pop(0)
            if short() <= 0 or short() > book.draws_left(slot, verifier=True):
                break
            req = open_one(node)
            if req is None:
                continue
            wait = book.requests[req]["not_before"] - book.clock()
            if wait > 0:
                book.sleep(wait)
            if not settle(node, req):
                break
            if again(node, req):
                queue.insert(0, node)
    if acceptance_ok(P, R, cert, check_wires=False) is None and any(d["kind"] == "wire" for d in cert.body["folds"]):
        why = R.record_wires(P, cert)
        if why:
            raise Refused(why)
    return out

def wallet_toll(wallet) -> dict:

    return {"id": os.urandom(16).hex(), "amount": wallet.P.strike_toll}

def pay(wallet, book: StrikeBook, outputs, folds=(), **kw):

    orig, got = wallet.collect, {}
    _strike_acceptance(wallet, book, got)

    def collect(req, avoid=(), skip_refusers=False):
        try:
            return orig(req, avoid, skip_refusers)
        except Stall:
            got.update(fill(wallet, book, req))
            why = sigs_ok(wallet.P, wallet.roster, req)
            if why:
                raise Stall("after strikes: " + why)
            return req

    wallet.collect = collect
    try:
        return wallet.pay(outputs, folds, **kw), got
    finally:
        del wallet.collect
        if "acceptance" in wallet.__dict__:
            del wallet.acceptance

def _strike_acceptance(wallet, book: StrikeBook, got: dict) -> None:

    if not _ok_ver(wallet.P):
        return
    orig_acc = wallet.acceptance

    def acceptance(cert, avoid=()):
        try:
            return orig_acc(cert, avoid)
        except Refused as x:
            if "refusal of this payment holds" in str(x.why):
                raise
            got.update(fill_accept(wallet, book, cert))
            from .core import acceptance_ok
            why = acceptance_ok(wallet.P, wallet.roster, cert, check_wires=False)
            if why:
                raise Refused("after checker strikes: " + why)
            return cert

    wallet.acceptance = acceptance

def _ok_ver(P) -> bool:
    return bool(getattr(P, "strike", False) and getattr(P, "strike_verifier", False))

def _slot_head(slot: bytes) -> dict:

    return {"strike-slot": slot.hex()}

def _case(wallet, book, opener, striker, slot: bytes, ping: dict | None = None) -> bool:

    P = wallet.P
    try:
        req = opener()
    except Refused:
        return False
    wait = book.requests[req]["not_before"] - book.clock()
    if wait > 0:
        book.sleep(wait)
    try:
        book.publish_randomness(req)
    except Refused:
        return None
    testimony = {}
    for w in book.draw(req):
        try:
            testimony[w] = witness(wallet.net, book, w, req, ping if ping is not None else _slot_head(slot))
        except Silent:
            pass
        except Refused:
            break
    if book.requests[req]["voided"] or len(testimony) < P.strike_need:
        return False
    striker(req, testimony)
    return True

def fill_consume(wallet, book: StrikeBook, fold, binding: bytes) -> dict:

    from . import bls
    from .core import bls_rotating, check_epoch, consume_at, consume_msg, consume_quorum_ok, credit_nullifier
    P, R = wallet.P, wallet.roster
    _on(P)
    if not getattr(P, "strike_vouch", False):
        raise Refused("strike: Params.strike_vouch is off")
    if "auth" not in fold:
        fold = wallet.authorize(fold, binding)
    cert, acct = fold["cert_obj"], wallet.account
    head = cert.spent_head()
    places, e = signer_places(P, R, head), check_epoch(P, R, head)
    ke = R.current() if bls_rotating(R) else None
    nul = credit_nullifier(cert, fold["out"], P)
    es = R.current() if getattr(P, "sign_epoch", False) else None
    slot, msg = use_slot_key(nul, acct), consume_at(P, consume_msg(nul, acct, binding, ke), es)
    got = {}

    def ask(seat, node=None):
        a = wallet.net.checkers[seat].consume(fold, acct, binding, ke=ke, **({} if node is None else {"for_node": node}),
                                              **({} if es is None else {"es": es}))
        k = R.bls_key(e if ke is None else ke, seat) if node is None else R.bls_key(book.repe(slot, node), seat)
        sig = bytes.fromhex(a["sig"])
        if k is None or not bls.verify(k, msg, sig):
            raise Refused("a bad consumption approval")
        if P.payee_vouch and "notice" in a:
            wallet._keep_notice(a["notice"], seat, cert)
        got[node or seat] = (seat, sig)

    silent = []
    for s in places:
        try:
            ask(s)
        except Exception:
            silent.append(s)

    def rep(node):
        y = book.rep(slot, node)
        if y is None or node not in book.struck_nodes.get(slot, ()) or node in got:
            return
        try:
            ask(y, node)
        except Exception:
            pass

    for node in silent:
        rep(node)
    for node in silent:
        short = P.n - len(got)
        if short <= 0 or short > book.draws_left(slot):
            break
        done = _case(wallet, book,
                     lambda: book.open_vouch_request(fold, acct, binding, node, places.index(node), wallet_toll(wallet)),
                     lambda req, t: book.strike_vouch(req, fold, acct, binding, t), slot)
        if done is None:
            break
        if done:
            rep(node)
    if len(got) < P.n:
        raise Stall(f"only {len(got)} consumption approvals of {P.n}, after strikes")
    q = {"signers": [s for s, _ in got.values()], "agg": bls.aggregate([x for _, x in got.values()]).hex(),
         "consumer": acct, "consumer_head": binding.hex()}
    if ke is not None:
        q["epoch"] = ke
    if es is not None:
        q["es"] = es
    why = consume_quorum_ok(P, R, cert, nul, q, acct, binding, fresh=True)
    if why:
        raise Stall("after strikes: " + why)
    return dict(fold, consume=q)

def fill_wire(wallet, book: StrikeBook, fold, binding: bytes) -> dict:

    from .core import approval_target, strike_wire_slot, wire_nullifier, wire_verifier_places
    P, R = wallet.P, wallet.roster
    _von(P)
    if not getattr(P, "strike_wire", False):
        raise Refused("strike: Params.strike_wire is off")
    if "auth" not in fold:
        fold = wallet.authorize(fold, binding)
    acct, w = wallet.account, fold["wire"]
    ver = wire_verifier_places(P, R, w)
    msg, e = approval_target(P, R, fold, acct, binding)
    slot = strike_wire_slot(wire_nullifier(w))
    got = {}

    def ask(seat, node=None):
        a = wallet.net.checkers[seat].approve(fold, acct, binding, **({} if node is None else {"for_node": node}))
        R.key(e if node is None else book.repe(slot, node), seat).verify(msg, bytes.fromhex(a["sig"]))
        got[node or seat] = {"seat": seat, "sig": one_hex(a["sig"])}

    silent = []
    for s in ver:
        try:
            ask(s)
        except Exception:
            silent.append(s)

    def rep(node):
        y = book.rep(slot, node)
        if y is None or node not in book.struck_nodes.get(slot, ()) or node in got:
            return
        try:
            ask(y, node)
        except Exception:
            pass

    for node in silent:
        rep(node)
    for node in silent:
        short = P.u - len(got)
        if short <= 0 or short > book.draws_left(slot, verifier=True):
            break
        done = _case(wallet, book,
                     lambda: book.open_wire_request(fold, acct, binding, node, P.m + ver.index(node), wallet_toll(wallet)),
                     lambda req, t: book.strike_wire(req, fold, acct, binding, t), slot)
        if done is None:
            break
        if done:
            rep(node)
    if len(got) < P.u:
        raise Stall(f"only {len(got)} wire verifier approvals of {P.u}, after strikes")
    return dict(fold, approvals=list(got.values()))

def pay_folds(wallet, book: StrikeBook, outputs, folds=(), **kw):

    cq, va = wallet.consume_quorum, wallet.verifier_approvals

    def consume_quorum(fold, binding=None):
        try:
            return cq(fold, binding)
        except Stall:
            if not getattr(wallet.P, "strike_vouch", False):
                raise
            return fill_consume(wallet, book, fold, binding if binding is not None else wallet.bind([], [fold]))

    def verifier_approvals(fold, binding=None):
        try:
            return va(fold, binding)
        except Stall:
            if fold["kind"] != "wire" or not getattr(wallet.P, "strike_wire", False):
                raise
            return fill_wire(wallet, book, fold, binding if binding is not None else wallet.bind([], [fold]))

    wallet.consume_quorum, wallet.verifier_approvals = consume_quorum, verifier_approvals

    _strike_acceptance(wallet, book, {})
    try:
        return wallet.pay(outputs, folds, **kw)
    finally:
        del wallet.consume_quorum, wallet.verifier_approvals
        if "acceptance" in wallet.__dict__:
            del wallet.acceptance

def fill_lapse(wallet, book: StrikeBook, pw: dict, auth, prev, sigs: dict, now: int) -> dict:

    from .core import lapse_cert_ok
    P, R = wallet.P, wallet.roster
    _on(P)
    head = pw["head"]
    slot, places, out = head_digest(head), signer_places(P, R, head), {}

    def rep(node):
        y = book.rep(slot, node)
        if y is None or node not in book.struck_nodes.get(slot, ()) or y in sigs:
            return
        try:
            sigs[y] = wallet.net.checkers[y].sign_lapse(pw, now, for_node=node)
            out[node] = y
        except (Silent, Refused, KeyError):
            pass

    silent = [s for s in places if s not in sigs]
    for node in silent:
        rep(node)
    for node in silent:
        if lapse_cert_ok(P, R, pw, head, sigs) is None:
            break
        if book.draws_left(slot) <= 0:
            break
        done = _case(wallet, book, lambda: book.open_lapse_request(pw, auth, prev, node, places.index(node),
                                                                   wallet_toll(wallet)),
                     lambda req, t: book.strike_lapse(req, pw, auth, prev, t), slot, head)
        if done is None:
            break
        if done:
            rep(node)
    return out
