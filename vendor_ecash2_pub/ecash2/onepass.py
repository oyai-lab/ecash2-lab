import contextlib
import itertools
import json
import math
import os
import random
import secrets
import sqlite3
import struct

from . import bls, compact, core, hidden
from .core import H, BadSignatureError, Certificate, Refused, Silent, Stall, VerifyKey

VER, PEER, REPLY, SEALED = 6, 6 | 128, 32, hidden.SEALED_OLD // 2
x, u4 = bytes.fromhex, struct.Struct(">I")
FRAME = 200_000
ANSWERS_AN_EPOCH = 4
TICKETS_AN_EPOCH = 16
TAG = {"sign": "sign2", "accept": "accept2", "consume": "consume2", "approve": "approve2", "abandon": "abandon2"}
SIGNERS = ("sign", "consume", "abandon")
BAD = (Refused, BadSignatureError, bls.BadKey, hidden.zk.ZkError, ValueError, KeyError, IndexError, TypeError, struct.error)

class View:

    def __init__(self, P, roster):
        self.P, self.roster, self.loose = P, roster, set()
        self.nb, self.vb = (P.m + 7) // 8, (P.v + 7) // 8
        self.rec = 192 + self.nb + self.vb
        self.rules_by_epoch = False

    def need(self, ok, why, guard=None):
        if not ok and guard not in self.loose:
            raise Refused(why)

    def seat_key(self, k):

        k = k.hex()
        return any(k in reg.values() for reg in reversed(self.roster.epochs))

    def posted(self, w):

        return not w or w in getattr(self.roster, "wire_posts", ())

def post_wires(roster, body):

    w, b = wires_of(body), core.binding_digest(body).hex()
    if w and all(roster.wire_consumed.get(d["nul"]) == b for d in body["folds"] if d["kind"] == "wire"):
        roster.wire_posts = getattr(roster, "wire_posts", frozenset()) | {w}

class Cut:

    def __init__(self, b):
        if len(b) > FRAME:
            raise Refused("too long for any door")
        self.b, self.i = bytes(b), 0

    def take(self, n):
        r = self.b[self.i:self.i + n]
        if n < 0 or len(r) != n:
            raise Refused("cut short")
        self.i += n
        return r

    def num(self):
        return u4.unpack(self.take(4))[0]

    def flag(self):
        v = self.take(1)[0]
        if v > 1:
            raise Refused("a flag that is neither 0 nor 1")
        return v

    def end(self):
        if self.i != len(self.b):
            raise Refused("bytes left over")

def spent(ref):
    return H("spent", x(ref["account"]), u4.pack(ref["index"]), u4.pack(ref["epoch"]), x(ref["beacon"]))

def ref_of(head):
    return {k: head[k] for k in ("account", "index", "epoch", "beacon")}

def ref_bytes(ref):
    return x(ref["account"]) + u4.pack(ref["index"]) + u4.pack(ref["epoch"]) + x(ref["beacon"])

def read_ref(c):
    return {"account": c.take(32).hex(), "index": c.num(), "epoch": c.num(), "beacon": c.take(32).hex()}

def leaf(o):
    return H("out-leaf", x(o["c"]), x(o["tag"]), H("sealed", x(o["sealed"])))

def outs_hash(leaves):
    return H("outs", bytes([len(leaves)]), *leaves)

def made(bd, outs):
    return H("made", bd, outs)

def wires_of(body):
    w = b"".join(x(d["nul"]) for d in body["folds"] if d["kind"] == "wire")
    return H("wire-record", core.binding_digest(body), w) if w else b""

def stmt(ref, md, nh, epoch, wires=b""):

    return H("statement", spent(ref), md, nh, u4.pack(epoch), H("wires", wires))

def made_of(body):
    return made(core.body_digest(body), outs_hash([leaf(o) for o in body["outputs"]]))

def statement(body):

    n = body["new_head"]
    return stmt(ref_of(body["old_head"]), made_of(body), core.head_digest(n), n["epoch"], wires_of(body))

def opening(body):

    n, w = body["new_head"], wires_of(body)
    return ref_bytes(ref_of(body["old_head"])) + made_of(body) + core.head_digest(n) + u4.pack(n["epoch"]) + bytes([bool(w)]) + w

def read_opening(c):
    ref, md, nh, e = read_ref(c), c.take(32), c.take(32), c.num()
    w = c.take(32) if c.flag() else b""
    return {"ref": ref, "made": md, "new": nh, "epoch": e, "wires": w, "st": stmt(ref, md, nh, e, w)}

def issued(V, ref):

    R, P = V.roster, V.P
    info = R.beacon_info.get(ref["beacon"])
    if info is None or R.beacons.get(ref["beacon"]) != ref["account"] or not 0 <= ref["index"] < core.slot_cap(P):
        return False
    if ref["index"] == 0:
        return ref["epoch"] == info[0]
    return info[0] <= ref["epoch"] <= min(R.current(), info[0] + P.lifetime + P.closing_window)

def places(V, ref, act):
    return (core.signer_places if act in SIGNERS else core.verifier_places)(V.P, V.roster, ref)

def joined(pl, shares):

    b = sum(1 << i for i, s in enumerate(pl) if s in shares)
    return bls.aggregate(list(shares.values())) + b.to_bytes((len(pl) + 7) // 8, "big")

def struck_at(V, ref):

    book = getattr(V.roster, "strike_book", None)
    if not getattr(V.P, "strike", False) or book is None:
        return None, None
    slot = book.op_slot.get(spent(ref))
    return (book, slot) if slot is not None else (None, None)

def struck_use(V, nul, acc):

    book = getattr(V.roster, "strike_book", None)
    if not getattr(V.P, "strike", False) or book is None:
        return None, None
    slot = core.strike_use_slot(nul, acc)
    return (book, slot) if slot in book.paid else (None, None)

def own_hard(V, ref, bd, d=None):

    book, slot = struck_at(V, ref)
    out = set(book.hard.get(slot, ())) if book is not None and book.paid.get(slot) == bd else set()
    if d is not None and d.get("credit") is not None:
        book, us = struck_use(V, d["credit"]["nul"], ref["account"])
        if book is not None and book.paid.get(us) == d["binding"]:
            out |= set(book.hard.get(us, ()))
    return out

def use_hard(V, binding):

    book = getattr(V.roster, "strike_book", None)
    if not getattr(V.P, "strike", False) or book is None:
        return set()
    return {e for s, b in book.paid.items() if b == binding and book.op_slot.get(s) == s for e in book.hard.get(s, ())}

def stand_ins(V, ref, act, st, use=None):

    if use is None:
        book, slot = struck_at(V, ref)
        ok = act in ("sign", "accept")
    else:
        book, slot = struck_use(V, *use)
        ok = act in ("consume", "approve")
    if not ok or book is None or book.st.get(slot) != st:
        return {}
    if act in ("accept", "approve") and not getattr(V.P, "strike_verifier", False):
        return {}
    pl, held, out = places(V, ref, act), set(places(V, ref, "sign")) | set(places(V, ref, "accept")), {}
    for node in sorted(book.struck_nodes.get(slot, ())):
        y, e = book.rep(slot, node), book.repe(slot, node)
        if node in pl and y is not None and y not in held and e is not None:
            bk, ek = V.roster.bls_key(e, y), V.roster.key(e, y)
            if bk is not None and ek is not None:
                out[node] = (y, bk, ek)
    return out

def bls_rot(V):

    return core.bls_rotating(V.roster)

def share_keys(V, ref, seats, ke=None):

    R = V.roster
    if not bls_rot(V):
        return [R.bls_key(ref["epoch"], s) for s in seats]
    if type(ke) is not int or not 0 <= ke <= R.current():
        return [None for _ in seats]
    return [R.bls_key(ke, s) if core.same_holder(R, s, ref["epoch"], ke) else None for s in seats]

def named(V, ref, act, st, part, use=None, ke=None):

    pl = places(V, ref, act)
    bits = int.from_bytes(part[96:], "big")
    if len(part) != 96 + (len(pl) + 7) // 8 or not bits or bits >> len(pl):
        return []
    seats = [s for i, s in enumerate(pl) if bits >> i & 1]
    keys = share_keys(V, ref, seats, ke)
    si = stand_ins(V, ref, act, st, use)
    hit = [i for i, s in enumerate(seats) if s in si]
    for take in itertools.product((True, False), repeat=len(hit)):
        ks = list(keys)
        for i, t in zip(hit, take):
            ks[i] = si[seats[i]][1] if t else ks[i]
        if None not in ks and bls.fast_aggregate_verify(ks, H(TAG[act], st), part[:96]):
            return seats
    return []

def both(V, ref, acts, st, rec, use=None, ke=None):

    return len(rec) == V.rec and issued(V, ref) and len(named(V, ref, acts[0], st, rec[:96 + V.nb], use, ke)) >= V.P.n and \
        len(named(V, ref, acts[1], st, rec[96 + V.nb:], use, ke)) >= V.P.u

def receipt_ok(V, ref, st, rec, ke=None):

    return both(V, ref, ("sign", "accept"), st, rec, None, ke)

def own_msg(st, seat, serial):
    return H("sign1", st, seat, struct.pack(">Q", serial))

def own_ok(V, ref, st, b, ne=None):

    pl = places(V, ref, "sign")
    if len(b) != 73 or b[0] >= len(pl):
        return None
    try:
        ke = key_ep(V, ref, ne)
        if ke != ref["epoch"] and V.roster.epochs[ref["epoch"]][pl[b[0]]] not in \
                V.roster.key_chain(pl[b[0]], V.roster.key(ke, pl[b[0]]).encode().hex()):
            raise ValueError("the place changed holder after the head was drawn")
        V.roster.key(ke, pl[b[0]]).verify(own_msg(st, pl[b[0]], int.from_bytes(b[1:9], "big")), b[9:])
        return pl[b[0]]
    except (BadSignatureError, ValueError, AttributeError):
        pass
    si = stand_ins(V, ref, "sign", st).get(pl[b[0]])
    try:
        if si is not None:
            si[2].verify(own_msg(st, si[0], int.from_bytes(b[1:9], "big")), b[9:])
            return pl[b[0]]
    except (BadSignatureError, ValueError, AttributeError):
        pass
    return None

CERT_MAX = 22_000
HEX = frozenset("0123456789abcdef")

def pack(o):

    if o is True:
        return b"t"
    if type(o) is int:
        return b"i" + struct.pack(">Q", o)
    if type(o) is str and o and len(o) % 2 == 0 and HEX.issuperset(o):
        return b"h" + struct.pack(">H", len(o) // 2) + x(o)
    if type(o) is str:
        return b"s" + bytes([len(o)]) + o.encode("ascii")
    if type(o) is list:
        return b"l" + struct.pack(">H", len(o)) + b"".join(map(pack, o))
    if type(o) is dict:
        return b"d" + bytes([len(o)]) + b"".join(pack(k) + pack(o[k]) for k in sorted(o))
    raise Refused("a body with a field of another kind")

def unpack(c, deep=5):
    k = c.take(1)
    if k == b"t":
        return True
    if k == b"i":
        return struct.unpack(">Q", c.take(8))[0]
    if k == b"h":
        return c.take(struct.unpack(">H", c.take(2))[0]).hex()
    if k == b"s":
        return c.take(c.take(1)[0]).decode("ascii")
    if k in (b"l", b"d") and deep:
        n = struct.unpack(">H", c.take(2))[0] if k == b"l" else c.take(1)[0]
        if k == b"l":
            return [unpack(c, deep - 1) for _ in range(n)]
        return {unpack(c, 0): unpack(c, deep - 1) for _ in range(n)}
    raise Refused("a body in no known form")

def cert_rec(V, cert):

    P, R = V.P, V.roster
    cert = core.deser(core.ser(cert))
    body, ref = cert.body, ref_of(cert.body["old_head"])
    ok, sp, vp = set(core.valid_signers(P, R, cert)), places(V, ref, "sign"), places(V, ref, "accept")
    took = todays_piece(V, "verifier", cert)[3]
    who = [s for s in sp if s in ok and len(cert.sigs[s]["sig"]) == 128][:P.n]
    acc = [s for s in vp if s in took][:P.u]
    V.need(len(who) == P.n and len(acc) == P.u, "today's certificate is not complete")
    bits = lambda pl, q: sum(1 << i for i, s in enumerate(pl) if s in q).to_bytes((len(pl) + 7) // 8, "big")
    b = pack(body) + x(cert.owner["vk"]) + x(cert.owner["sig"]) + bits(sp, who) + \
        b"".join(struct.pack(">Q", cert.sigs[s]["serial"]) + x(cert.sigs[s]["sig"]) for s in who) + \
        bits(vp, acc) + b"".join(x(cert.accept[s]) for s in acc)
    V.need(len(b) <= CERT_MAX, "today's certificate is too long for one request")
    rec = u4.pack(len(b)) + b
    V.need(proven(V, ref, statement(body), rec, True, wires_of(body)), "today's certificate does not hold")
    return rec

def read_cert(V, rec):

    V.need(len(rec) >= 4 and u4.unpack(rec[:4])[0] == len(rec) - 4 <= CERT_MAX, "today's certificate: its length")
    c = Cut(rec[4:])
    body = unpack(c)
    V.need(type(body) is dict and core.body_shape_ok(body) and core.ints_bounded(body) and pack(body) == c.b[:c.i], "today's body: not in its one form")
    vk, sig, ref = c.take(32).hex(), c.take(64).hex(), ref_of(body["old_head"])

    def some(act, size, need):
        pl = places(V, ref, act)
        bits = int.from_bytes(c.take((len(pl) + 7) // 8), "big")
        V.need(not bits >> len(pl) and bin(bits).count("1") == need, "today's certificate: its map of seats")
        return {s: c.take(size) for i, s in enumerate(pl) if bits >> i & 1}
    sigs = {s: {"serial": int.from_bytes(q[:8], "big"), "sig": q[8:].hex()} for s, q in some("sign", 72, V.P.n).items()}
    acc = {s: q.hex() for s, q in some("accept", 64, V.P.u).items()}
    c.end()
    return Certificate(body, sigs, [], None, None, acc, {"vk": vk, "sig": sig})

def proven(V, ref, st, rec, old, wires, ke=None):

    if not old:
        return V.posted(wires) and receipt_ok(V, ref, st, rec, ke)
    P, R, cert = V.P, V.roster, read_cert(V, rec)
    V.need(statement(cert.body) == st and ref_of(cert.body["old_head"]) == ref and issued(V, ref), "today's certificate is for something else", "cert_body")
    V.need(not core.new_form(P, R, cert.body["old_head"]), "today's certificate for a head of the new form", "cert_form")
    why = core.sigs_ok(P, R, cert) or core.owner_auth_ok(P, cert, R)
    V.need(why is None, f"today's certificate: {why}", "cert_signers")
    why = core.vouch_proof(P, R, cert)
    V.need(why is None, f"today's certificate: {why}", "cert_accept")
    return True

def take_rec(V, c, old):

    if not old:
        return c.take(V.rec)
    n = c.take(4)
    V.need(u4.unpack(n)[0] <= CERT_MAX, "today's certificate is too long")
    return n + c.take(u4.unpack(n)[0])

QUIT_MORE = 66
NOT_SHOWN = "the payment given up is not the one shown, of this head and with this credit"
DEAD = 4

def gone_msg(ref, st, binding, ke=None):

    if ke is not None:
        return H("gone", spent(ref), st, binding, u4.pack(ke))
    return H("gone", spent(ref), st, binding)

def gone_ok(V, ref, g):

    ke = u4.unpack(g["ke"])[0] if bls_rot(V) and len(g.get("ke", b"")) == 4 else None
    if bls_rot(V) and ke is None:
        return False
    return issued(V, ref) and len(named(V, ref, "abandon", gone_msg(ref, g["st"], g["binding"], ke), g["part"], None, ke)) >= V.P.n

def gone_bytes(g):

    return g["st"] + g["binding"] + g["part"] + g.get("ke", b"")

def read_gone(V, c):
    g = {"st": c.take(32), "binding": c.take(32), "part": c.take(96 + V.nb)}
    if bls_rot(V):
        g["ke"] = c.take(4)
    return g

def spend_bytes(body):

    q, out = body["new_head"], body["outputs"][0]
    return x(q["balance_c"]) + x(q["fee_credit_c"]) + u4.pack(q["epoch"]) + u4.pack(body["fee"]) + \
        (struct.pack(">QQ", *body["band"]) if "band" in body else b"") + x(out["c"]) + x(out["tag"]) + x(out["sealed"]) + \
        x(body["zk"]["rp"]) + x(body["zk"]["balance"])

def spend_len(V):
    return 96 + 8 + (16 if hidden.PROFILES[V.P.profile].bands else 0) + 80 + SEALED + proof_len(V)

def read_spend(V, c, old):

    P, R = V.P, V.roster
    new = {"account": old["account"], "index": old["index"] + 1, "beacon": old["beacon"], "balance_c": c.take(48).hex(),
           "fee_credit_c": c.take(48).hex(), "epoch": c.num()}
    body = {"old_head": old, "new_head": new, "fee": c.num(), "profile": P.profile, "epoch": old["epoch"],
            "roster": R.digest(old["epoch"]), "places": H("places", core.canon(core.named_signer_places(P, R, old))).hex()}

    if hidden.PROFILES[P.profile].bands:
        body["band"] = list(struct.unpack(">QQ", c.take(16)))
    body["outputs"] = [{"c": c.take(48).hex(), "tag": c.take(32).hex(), "sealed": c.take(SEALED).hex()}]
    body["zk"] = {"rp": c.take(proof_len(V) - 80).hex(), "balance": c.take(80).hex()}
    return body

def fold_of(cr):
    return [{"kind": "credit", "nul": cr["nul"].hex(), "c": cr["c"]}]

def shown_gone(V, g, old, cr):

    c = Cut(g["spend"])
    body = dict(read_spend(V, c, old), folds=fold_of(cr))
    c.end()
    return core.binding_digest(body) == g["binding"] and statement(body) == g["st"]

def rotating(V):
    return bool(getattr(V.roster, "key_rotation", False))

def key_ep(V, ref, ne):

    return ne if rotating(V) and ne is not None else ref["epoch"]

def key_at(V, ref, n, ne=None):

    reg = V.roster.epochs[ref["epoch"]]
    if n >= len(reg):
        raise Refused("no such seat")
    s = sorted(reg)[n]
    if not rotating(V) or ne is None:
        return x(reg[s])
    R = V.roster
    k = R.key(ne, s) if type(ne) is int and 0 <= ne <= R.current() else None
    if k is None or reg[s] not in R.key_chain(s, k.encode().hex()):
        raise Refused("the runner's place changed holder after the head was drawn")
    return k.encode()

def keys_now(V, ref, n):

    if not rotating(V):
        return [key_at(V, ref, n)]
    R, out = V.roster, []
    for e in range(ref["epoch"], R.current() + 1):
        if R.age(e, R.current()) <= V.P.epoch_grace:
            try:
                k = key_at(V, ref, n, e)
            except Refused:
                continue
            if k not in out:
                out.append(k)
    V.need(out, NO)
    return out

class Link(bytes):

    held = frozenset()

def owns(link, key):

    return link == key or key in getattr(link, "held", ())

def grant_head(ref, bd, salt):

    return H("grant-head", spent(ref), bd, salt)

def salt_of(body):
    return H("grant-salt", x(body["zk"]["rp"]), x(body["zk"]["balance"]))

def grant_for(binding, gh):

    return H("grant-for", binding, gh)

def grant_at(reply_hash, ref, bd):

    return H("grant-at", reply_hash, spent(ref), bd)

def grant_msg(until, at, key, what):
    return H("runner-grant-2", u4.pack(until), at, key, what)

def grant(V, owner, body, n, until, reply):

    ref = ref_of(body["old_head"])
    bd = core.body_digest(body)
    gh = grant_head(ref, bd, salt_of(body))
    return u4.pack(n) + u4.pack(until) + owner.sign(
        grant_msg(until, grant_at(H("reply", reply), ref, bd), key_at(V, ref, n, body["new_head"]["epoch"]),
                  grant_for(core.binding_digest(body), gh))).signature

def gone_list(V, dead):

    return H("gone-list", *([] if "gone_list" in V.loose else [bytes([bool(g["used"])]) + gone_bytes(g) for g in dead]))

def owner2(ref, bd, st, gone):

    return H("owner-spend-4", spent(ref), bd, st, gone)

def proof_len(V, shape={}):

    k = V.P.profile
    if k not in shape:
        prof = hidden.PROFILES[k]
        shape[k] = compact.proof_size(hidden._widths(prof, 1, prof.bands[0] if prof.bands else None, False))
    return shape[k] + 80

def request(V, owner, body, prev, credit, n, until, reply, dead=()):

    o, f = body["old_head"], body["folds"]
    bd, ref = core.body_digest(body), ref_of(o)
    dead = [dict(g, used=bool(f and g["used"])) for g in dead]
    b = bytes([VER, 1, len(f) + 2 * len(dead) + 16 * prev["old"] + 32 * bool(f and credit.old)]) + reply + bytes(owner.verify_key) + u4.pack(o["index"]) + u4.pack(o["epoch"]) + \
        x(o["beacon"]) + x(o["balance_c"]) + x(o["fee_credit_c"]) + spend_bytes(body)
    if f:
        b += credit.part() + credit.rec
    b += prev["made"] + u4.pack(prev["epoch"]) + bytes([bool(prev["wires"])]) + prev["wires"] + prev["rec"]
    b += b"".join(bytes([g["used"]]) + gone_bytes(g) + (g["spend"] if g["used"] else b"") for g in dead)
    b += owner.sign(owner2(ref, bd, statement(body), gone_list(V, dead))).signature
    if f:
        b += owner.sign(use_word(x(f[0]["nul"]), o["account"], core.binding_digest(body), [g["binding"] for g in dead if g["used"]],
                                 spent(ref))).signature
    return b + grant(V, owner, body, n, until, reply)

def use_word(nul, acc, binding, path, at):

    m = core.auth_msg(nul, acc, binding)
    return H("use-word", m, at, *path) if path else m

def peer_form(b):

    return bytes([PEER]) + b[1:3] + H("reply", b[3:3 + REPLY]) + b[3 + REPLY:]

def split(flags):

    if flags >> 6 or flags & 33 == 32:
        raise Refused("marks of no known kind")
    return flags & 1, flags >> 1 & 7, flags >> 4 & 1, flags >> 5

def read_credit(V, c, old):

    ref, bd, nh, e = read_ref(c), c.take(32), c.take(32), c.num()
    k, n, wired = c.take(1)[0], c.take(1)[0], c.flag()
    C, tag, sealed, claim = c.take(48), c.take(32), c.take(32), c.take(32)
    V.need(k < n, "credit: place")
    rest = [c.take(32) for _ in range(n - 1)]
    w = c.take(32) if wired else b""
    rec = take_rec(V, c, old)
    md = made(bd, outs_hash(rest[:k] + [H("out-leaf", C, tag, sealed)] + rest[k:]))
    piece = ref_bytes(ref) + md + nh + u4.pack(e) + bytes([bool(w)]) + w
    return {"ref": ref, "bd": bd, "nul": H("credit", bd, k), "c": C.hex(), "dated": e, "opening": piece, "rec": rec,
            "st": stmt(ref, md, nh, e, w), "wires": w, "claim": claim, "tag": tag.hex(), "old": old}

def check_credit(V, cr, acc):

    V.need(hidden.payee_tag(acc, cr["claim"]) == cr["tag"], "not this owner's credit", "credit_owner")
    V.need(cr["old"] or V.posted(cr["wires"]), "credit: wires not recorded")
    V.need(proven(V, cr["ref"], cr["st"], cr["rec"], cr["old"], cr["wires"], cr["dated"]), "credit: receipt", "credit_receipt")

def in_time(V, cr, beacon, at):

    R, P = V.roster, V.P
    V.need(core.head_currency(R, cr["ref"]) == core.head_currency(R, {"beacon": beacon}), "another currency")
    V.need(cr["dated"] <= at and R.age(cr["dated"], at, P.fixes["windows_in_time"]) <= P.fold_window, "credit out of date",
           "credit_date")
    why = core.credit_life_ok(P, R, cr["ref"]["beacon"], cr["dated"])
    V.need(not why, why or "", "credit_life")

def read_request(V, b, link, role, batch=None, admit=None):

    P, R, c = V.P, V.roster, Cut(b)
    V.need(c.take(1)[0] == (VER if role == "runner" else PEER), "not the form this door takes")
    V.need(c.take(1)[0] == 1, "one payee only")
    nf, nd, pold, cold = split(c.take(1)[0])
    V.need(nd <= DEAD, "too many bodies given up")
    rh = c.take(32)
    vkb = c.take(32)
    vk, acc = VerifyKey(vkb), core.account_of(vkb)
    old = {"account": acc, "index": c.num(), "epoch": c.num(), "beacon": c.take(32).hex(), "balance_c": c.take(48).hex(),
           "fee_credit_c": c.take(48).hex()}
    V.need(old["index"] > 0 and issued(V, old), "no such head")
    V.need(core.new_form(P, R, old), "this head is spent in today's form")
    body = read_spend(V, c, old)
    at = c.i
    cr = read_credit(V, c, cold) if nf else None
    credit_bytes = b[at:c.i]
    body["folds"] = fold_of(cr) if nf else []
    md, pe = c.take(32), c.num()
    pw = c.take(32) if c.flag() else b""
    prec = take_rec(V, c, pold)
    dead = []
    for _ in range(nd):
        g = dict(used=c.flag(), **read_gone(V, c))
        V.need(nf or not g["used"], "no credit to free")
        dead.append(dict(g, spend=c.take(spend_len(V)) if g["used"] else b""))
    own, auth, g = c.take(64), c.take(64) if nf else b"", c.take(72)
    c.end()
    bd, binding = core.body_digest(body), core.binding_digest(body)
    until, key = u4.unpack(g[4:8])[0], key_at(V, old, u4.unpack(g[:4])[0], body["new_head"]["epoch"])
    rh = H("reply", rh) if role == "runner" else rh
    gh = grant_head(old, bd, salt_of(body))
    at = grant_at(rh, old, bd)
    vk.verify(grant_msg(until, at, key, grant_for(binding, gh)), g[8:])
    V.need(owns(link, key), "the link's key is not the runner's", "runner_link")
    V.need(R.current() <= until, "the grant has ended")
    gone = gone_list(V, dead)
    vk.verify(owner2(old, bd, statement(body), gone), own)
    if nf:
        path = [g["binding"] for g in dead if g["used"]]
        vk.verify(use_word(cr["nul"], acc, binding, path if "path_word" not in V.loose else [], spent(old)), auth)
    if admit is not None:
        admit(old, bd)
    if nf:
        in_time(V, cr, old["beacon"], body["new_head"]["epoch"] if role == "accept" else R.current())
        check_credit(V, cr, acc)
    V.need(pold or V.posted(pw), "the predecessor's wires are not recorded")
    pref = dict(ref_of(old), index=old["index"] - 1, epoch=pe)
    V.need(proven(V, pref, stmt(pref, md, core.head_digest(old), old["epoch"], pw), prec, pold, pw, old["epoch"]), "the predecessor was "
           "never accepted", "predecessor")
    V.need(not core.stage1_applies(P, body, R) and not P.stated_totals, "not built in this form: use no value here")
    V.need(all(shown_gone(V, g, old, cr) for g in dead if g["used"]), NOT_SHOWN, "free_body")
    V.need(all(gone_ok(V, old, g) for g in dead), "an earlier body of this head was not given up", "gone_quorum")
    V.need(statement(body) not in [g["st"] for g in dead], "this body was given up")
    why = core.lifetime_ok(P, R, body) or core.evidence_lock_ok(P, R, body) or \
        core.Proof.check(P, body, [d["c"] for d in body["folds"]], R, batch)

    V.need(not why, f"proof or lifetime: {why}")
    return {"body": body, "bd": bd, "binding": binding, "st": statement(body), "credit": cr, "credit_bytes": credit_bytes,
            "owner": {"vk": vkb.hex(), "sig": own.hex(), "gone": gone.hex()}, "auth": auth, "grant": g, "reply": rh, "at": at, "key": key, "gh": gh,
            "vk": vk, "dead": dead, "path": [g for g in dead if g["used"]],
            "use_ke": body["new_head"]["epoch"] if nf and bls_rot(V) else None}

def use_msg(nul, acc, binding, path=(), at=b"", ke=None):

    if ke is not None:
        return H("use-again-ke", nul, acc, binding, at, u4.pack(ke), *path) if path else H("use-ke", nul, acc, binding, u4.pack(ke))
    return H("use-again", nul, acc, binding, at, *path) if path else H("use", nul, acc, binding)

def use_of(d):

    ref = ref_of(d["body"]["old_head"])
    return use_msg(d["credit"]["nul"], ref["account"], d["binding"], [g["binding"] for g in d["path"]], spent(ref), d.get("use_ke"))

def use_key(d):

    return d["credit"]["nul"], d["body"]["old_head"]["account"]

def use_packet(d):

    path, o = d["path"], d["body"]["old_head"]
    tail = bytes([len(path)]) + ref_bytes(ref_of(o)) + x(o["balance_c"]) + x(o["fee_credit_c"]) + \
        b"".join(gone_bytes(g) + g["spend"] for g in path) if path else b""
    return bytes([PEER, 1 + 8 * bool(path) + 2 * d["credit"]["old"]]) + x(d["owner"]["vk"]) + d["binding"] + d["grant"][4:8] + d["at"] + d["key"] + d["gh"] + \
        d["grant"][8:] + d["auth"] + d["credit_bytes"] + tail + (u4.pack(d["use_ke"]) if d.get("use_ke") is not None else b"")

def use_slot(nul, acc):

    return {"account": H("use-slot", nul, x(acc)).hex(), "index": 0}

def read_use(V, b, link, admit=None, placed=lambda ref: None, costly=None):

    c = Cut(b)
    kind = c.take(2)
    V.need(kind[0] == PEER and kind[1] in (1, 3, 9, 11), "use request")
    vkb, binding, until, rh, key, gh, gs, auth = (c.take(k) for k in (32, 32, 4, 32, 32, 32, 64, 64))
    vk, acc = VerifyKey(vkb), core.account_of(vkb)
    vk.verify(grant_msg(u4.unpack(until)[0], rh, key, grant_for(binding, gh)), gs)
    V.need(owns(link, key), "the link's key is not the runner's", "runner_link")
    V.need(V.seat_key(key), "the runner is no seat", "runner_seat")
    V.need(V.roster.current() <= u4.unpack(until)[0], "the grant has ended")
    cr, path, at = read_credit(V, c, kind[1] >> 1 & 1), [], None
    if kind[1] & 8:
        k = c.take(1)[0]
        V.need(0 < k <= DEAD, "use request")
        at = dict(read_ref(c), balance_c=c.take(48).hex(), fee_credit_c=c.take(48).hex())
        path = [dict(read_gone(V, c), spend=c.take(spend_len(V))) for _ in range(k)]
        V.need(at["account"] == acc, "another account's head")
    ke = c.num() if bls_rot(V) else None
    c.end()
    cr["use_ke"] = ke
    placed(cr["ref"])
    vk.verify(use_word(cr["nul"], acc, binding, [g["binding"] for g in path] if "path_word" not in V.loose else [],
                       spent(at) if path else b""), auth)
    if admit is not None and "own_allowance" in V.loose:
        admit({"account": cr["nul"].hex(), "index": 0}, binding)
    V.need(hidden.payee_tag(acc, cr["claim"]) == cr["tag"], "not this owner's credit", "credit_owner")
    with costly(use_slot(cr["nul"], acc), binding) if costly else contextlib.nullcontext():
        check_credit(V, cr, acc)
    if admit is not None:
        admit(use_slot(cr["nul"], acc), binding)
    V.need(not path or issued(V, at), "no such head")
    V.need(all(shown_gone(V, g, at, cr) for g in path), NOT_SHOWN, "free_body")
    V.need(all(gone_ok(V, at, g) for g in path), "the payment that holds this credit was not given up", "free_quorum")
    path = [g["binding"] for g in path]
    V.need(len({binding, *path}) == len(path) + 1, "use request")
    return cr, acc, binding, use_msg(cr["nul"], acc, binding, path, spent(at) if path else b"", ke), path

def read_sign(V, b, link, role="sign", batch=None, admit=None):

    V.need(len(b) <= FRAME, "too long for any door")
    nf = bool(b[2:3]) and split(b[2])[0]
    cutoff = len(b) - (V.rec if nf else 0)
    d = read_request(V, b[:cutoff], link, role, batch, admit)
    if nf:
        cr = d["credit"]
        V.need(both(V, cr["ref"], ("consume", "approve"), use_of(d), b[cutoff:], use_key(d), d.get("use_ke")), "the credit's seats did not all answer for this body", "round1_answers")
    return d

def cut_accept(V, b):

    c = Cut(b)
    ask, part = c.take(c.num()), c.take(96 + V.nb)
    owns = [c.take(73) for _ in range(bin(int.from_bytes(part[96:], "big")).count("1"))]
    c.end()
    return ask, part, owns

def signers_ok(V, ref, st, part, owns, ne=None):
    who = named(V, ref, "sign", st, part, None, ne)
    V.need(len(who) >= V.P.n, "too few signers", "n_signers")
    V.need([own_ok(V, ref, st, s, ne) for s in owns] == who, "a signer's own statement is missing", "own_statements")

def read_accept(V, b, link, batch=None, admit=None):
    ask, part, owns = cut_accept(V, b)
    d = read_sign(V, ask, link, "accept", batch, admit)
    signers_ok(V, d["body"]["old_head"], d["st"], part, owns, d["body"]["new_head"]["epoch"])
    return d

KINDS = {1: ("signer", "sign"), 2: ("verifier", "accept"), 3: ("signer", None), 4: ("abandoner", "abandon")}
USES = {5: "consume", 6: "approve", 9: "consume", 10: "approve"}

def use_piece(act, cr, acc, binding, part, path=(), at=b"", ke=None):
    more = at + bytes([len(path)]) + b"".join(path) if path else b""
    return bytes([VER, (5 if act == "consume" else 6) + 4 * bool(path)]) + ref_bytes(cr["ref"]) + cr["nul"] + x(acc) + binding + \
        (u4.pack(ke) if ke is not None else b"") + more + part

def read_piece(V, b):

    c = Cut(b)
    V.need(c.take(1)[0] == VER, "evidence of no known version")
    k = c.take(1)[0]
    if k in USES:
        ref, nul, acc, binding = read_ref(c), c.take(32), c.take(32).hex(), c.take(32)
        ke = c.num() if bls_rot(V) else None
        path, at = [], b""
        if k > 8:
            at, n = c.take(32), c.take(1)[0]
            V.need(0 < n <= DEAD, "use evidence")
            path = [c.take(32) for _ in range(n)]
        part = c.take(96 + (V.nb if USES[k] == "consume" else V.vb))
        c.end()
        return USES[k] + " " + nul.hex(), ref, (acc, *path, binding), \
            set(named(V, ref, USES[k], use_msg(nul, acc, binding, path, at, ke), part, None, ke))
    V.need(k in KINDS, "evidence of no known kind")
    o = read_opening(c)
    role, act = KINDS[k]
    ke = o["epoch"] if bls_rot(V) else None
    says = gone_msg(o["ref"], o["st"], c.take(32), ke) if act == "abandon" else o["st"]
    part = c.take(96 + (V.nb if act in SIGNERS else V.vb)) if act else c.take(73)
    c.end()
    who = set(named(V, o["ref"], act, says, part, None, ke)) if act else {own_ok(V, o["ref"], o["st"], part, o["epoch"])} - {None}
    return role, o["ref"], o["st"], who

class Today:

    def __init__(self, role, thing):
        self.role, self.thing = role, thing

def todays_piece(V, role, thing):

    P, R = V.P, V.roster
    role = next((q for q in ("signer", "verifier", "abandoner") if type(role) is str and role == q), None)
    V.need(role is not None, "evidence of no known kind")
    thing = json.loads(core.canon(thing)) if role == "abandoner" else core.deser(core.ser(thing))
    if role == "abandoner":
        body, b = thing["body"], core.rel_binding(P, thing)
        msg, sigs = core.abandon_msg(b), thing["sigs"]
    else:
        body = thing.body
        msg, sigs = core.accept_msg(thing.digest()), thing.accept or {}
    ref = ref_of(body["old_head"])
    if role == "signer":
        return role, ref, statement(body), set(core.valid_signers(P, R, thing))
    who = set()
    ke = ref["epoch"]
    fate = role == "abandoner" and rotating(V)
    if role == "verifier" or fate:
        try:
            ke = core.key_epoch(P, R, body) if role == "verifier" else core.fate_key_epoch(P, R, body)
        except (Refused, KeyError, TypeError):
            return role, ref, statement(body), who
    for s in places(V, ref, "abandon" if role == "abandoner" else "accept"):
        try:
            if fate and ke != ref["epoch"] and not core.same_holder(R, s, ref["epoch"], ke):
                continue
            if role == "verifier":
                R.key(ke, s).verify(*core.acc_pair(P, R, body, thing.digest(), x(sigs[s])))
            else:
                R.key(ke, s).verify(msg, x(sigs[s]))
            who.add(s)
        except (KeyError, BadSignatureError, ValueError, TypeError, AttributeError):
            pass
    return role, ref, statement(body), who

def conflict(V, a, b):

    V.need(all(type(q) in (bytes, Today) for q in (a, b)), "evidence is bytes, or a certificate in today's form")
    (ra, ha, sa, wa), (rb, hb, sb, wb) = (read_piece(V, q) if type(q) is bytes else todays_piece(V, q.role, q.thing) for q in (a, b))
    if ha != hb or not issued(V, ha):
        return []
    differ = sa[:len(sb)] != sb[:len(sa)] if type(sa) is tuple is type(sb) else sa != sb
    bad = differ if ra == rb != "abandoner" else {ra, rb} == {"signer", "abandoner"} and sa == sb
    reg = V.roster.epochs[ha["epoch"]]
    return [(s, ha["epoch"], reg[s]) for s in sorted(wa & wb)] if bad else []

def read_note(V, a, b):

    sides = lambda q: [Today(role, core.deser(q)) for role in ("signer", "verifier")] if q[:1] == b"{" else [q]
    return sorted({bond for p in sides(a) for q in sides(b) for bond in conflict(V, p, q)})

def false_proof(V, b):

    V.need(b[:1] == bytes([VER]) and b[1:2] in (b"\7", b"\x08"), "evidence of no known kind")
    act = "sign" if b[1] == 7 else "accept"
    if not V.rules_by_epoch:
        return []
    cutoff = len(b) - 96 - (V.nb if act == "sign" else V.vb)
    body = read_body(V, b[2:cutoff])
    ref = ref_of(body["old_head"])
    try:
        rate = core.body_rate(V.P, V.roster, body)
    except Refused:
        return []
    if not issued(V, ref) or body["fee"] < core.fee_for(V.P, body["outputs"], rate) or core.Proof.check(V.P, body, [d["c"] for d in body["folds"]], V.roster) is None:
        return []
    reg = V.roster.epochs[ref["epoch"]]
    return [(s, ref["epoch"], reg[s]) for s in sorted(named(V, ref, act, statement(body), b[cutoff:], None, body["new_head"]["epoch"]))]

BODIES = 4
LOOKS = 8
ALL_LOOKS = 64
BAD_RECEIPTS = 64

class NotStored(Refused):
    pass

NO = "no answer here"

class Seat:

    def __init__(self, net, checker):
        self.net, self.V, self.c = net, net.V, checker

    def key(self):

        if not rotating(self.V):
            return self.c.vk
        R, c = self.V.roster, self.c
        out = Link(c.vk)
        out.held = frozenset(sk.verify_key.encode() for k, sk in c.ring.items() if R.key_live(k, R.current(), self.V.P.epoch_grace))
        return out

    def _awake(self):
        self.c.calls += 1
        if self.c.behavior == "silent":
            raise Silent(self.c.seat)

    def _at(self, ref, act):
        self.c._my_epoch_ok(ref)
        return self.c.seat in places(self.V, ref, act)

    def _share(self, act, st, ke=None, ref=None):

        c = self.c
        if not bls_rot(self.V):
            return bls.sign(c.bsk, H(TAG[act], st))
        if ke is None:
            raise Silent(f"{c.seat}: no key epoch for this share")
        if ref is not None and not core.same_holder(self.V.roster, c.seat, ref["epoch"], ke):
            raise Silent(f"{c.seat}: the place changed holder after the head was drawn")
        return bls.sign(c.bsk_for(ke), H(TAG[act], st))

    def _guard(self, inv, table, key, val, what):
        g = getattr(self.c, "guard", None)
        if g is not None and self.c.behavior == "honest":
            g._once(inv, getattr(g, table), key, val, what)

    def _keep(self, stage, bd, data):

        stage = "one" if "stage_rows" in self.V.loose else stage
        self.c.mem.claim(H("kept", stage, bd), b"", lambda s: b"", data)

    def _signed(self, row):

        c = core.deser(row[3])
        return bytes([VER, 3]) + opening(c.body) + row[2][96:] if len(row[2]) == 169 else \
            core.ser(core.evidence_cert(self.V.P, self.V.roster, c, (self.c.seat, row[1], row[2])))

    def _saw_two(self, slot, r, bd, piece, took=None):

        self.c.mem.note(H("notice", "one", slot, r[3], bd), r[4], piece)
        first, rec = self._kept("took", r[3]), self._kept("receipt", r[3])
        if first is None and rec and rec[:2] == bytes([PEER, 5]):
            o = read_copy(self.V, rec)
            first = bytes([VER, 2]) + rec[2:2 + len(rec) - 2 - COPY_REST - self.V.rec] + o["rec"][96 + self.V.nb:]
        if took and first:
            self.c.mem.note(H("notice", "took", slot, r[3], bd), first, took)

    def _placed(self, act, link):

        def admit(ref, what):
            self.V.need(self._at(ref, act), "not a signer of this head" if act == "sign" else "not a verifier of this head")
            self._admit(ref, what, act, link)
        return admit

    def _kept(self, stage, bd):
        r = self.c.mem.lookup(H("kept", "one" if "stage_rows" in self.V.loose else stage, bd))
        return None if r is None else r[3]

    def _admit(self, ref, what, door=None, link=b""):

        key = (ref["account"], ref["index"], self.V.roster.current())
        self.V.need(any(self.c.mem.claim(H("looked", *key, i), what, lambda s: b"")[0] != "conflict" for i in range(BODIES)),
                    "too many different requests for this head or credit in this epoch", "admission")
        self.V.need(door is None or any(self.c.mem.claim(H("again", door.encode(), ref["account"], ref["index"], what, link, self.V.roster.current(), i), b"",
                                         lambda s: b"")[0] == "new" for i in range(LOOKS)),
                    "the same request too often in this epoch", "repeats")
        self.V.need(door is None or any(self.c.mem.claim(H("again-all", door.encode(), ref["account"], ref["index"], what, self.V.roster.current(), i), b"",
                                         lambda s: b"")[0] == "new" for i in range(ALL_LOOKS)),
                    "the same request from too many runners in this epoch", "repeats_all")

    @contextlib.contextmanager
    def _costly(self, link, slot=None, what=None):

        mem, now = self.c.mem, self.V.roster.current()
        bad = self.c.__dict__.setdefault("bad_receipts", {})
        self.V.need(slot is None or mem.lookup(H("again", b"use", slot["account"], slot["index"], what, link, now, LOOKS - 1)) is None,
                    "the same request too often in this epoch", "repeats")
        self.V.need(bad.get(link, (now, 0)) < (now, BAD_RECEIPTS), "too many bad receipts from this runner", "bad_receipts")
        try:
            yield
        except BAD:
            then, n = bad.get(link, (now, 0))
            bad[link] = (now, n + 1 if then == now else 1)
            raise

    def use(self, b, link):
        self._awake()
        V = self.V
        cr, acc, binding, msg, path = read_use(V, b, link, lambda r, what: self._admit(r, what, "use", link), lambda ref: V.need(
            self._at(ref, "consume") or self._at(ref, "approve"), "not a seat of the credit's head"), lambda slot, what: self._costly(link, slot, what))
        return self._use(cr, acc, binding, msg, path, self._at(cr["ref"], "consume"))

    def fill_use(self, b, link, node):

        self._awake()
        c, V = self.c, self.V
        R = V.roster

        def placed(ref):
            held = set(places(V, ref, "consume")) | set(places(V, ref, "approve"))
            V.need(type(node) is str and node in held and c.seat not in held, "strike: not a replacement for a seat of this credit")
        cr, acc, binding, msg, path = read_use(V, b, link, lambda r, what: self._admit(r, what, "fill_use", link), placed,
                                               lambda slot, what: self._costly(link, slot, what))
        signer = node in places(V, cr["ref"], "consume")
        si = stand_ins(V, cr["ref"], "consume" if signer else "approve", msg, (cr["nul"], acc)).get(node)
        V.need(si is not None and si[0] == c.seat, "strike: not this place's replacement for this use (R)")
        book = R.strike_book
        book.may_replace_sign(node, c.seat, core.strike_use_slot(cr["nul"], acc), binding)
        e = book.repe(core.strike_use_slot(cr["nul"], acc), node)
        k = None if e is None else R.key(e, c.seat)
        if k is None or not (k.encode() == c.vk or (rotating(V) and k.encode() in c.held)) or c.seat in R.tombstoned:
            raise Silent(f"{c.seat}: not the replacement's key")
        return self._use(cr, acc, binding, msg, path, signer, rep=e)

    def _use(self, cr, acc, binding, msg, path, signer, rep=None):
        V, mem = self.V, self.c.mem
        ref = cr["ref"]
        sk = (rep, None) if rep is not None else (cr.get("use_ke"), ref)
        if self.c.behavior == "rotten":
            return self._share("consume" if signer else "approve", msg, *sk)
        book, us = struck_use(V, cr["nul"], acc)
        V.need(book is None or book.paid.get(us) == binding, "strike: this credit is recorded paid for another payment (O)")
        if signer:
            in_time(V, cr, ref["beacon"], V.roster.current())

        piece = core.ser(core.evidence_cert(V.P, V.roster, read_cert(V, cr["rec"]))) if cr["old"] else \
            bytes([VER, 1]) + cr["opening"] + cr["rec"][:96 + V.nb]

        took = piece if cr["old"] else bytes([VER, 2]) + cr["opening"] + cr["rec"][96 + V.nb:]
        head, slot = (ref["account"], ref["index"]), core.vouch_key(ref)
        if signer:

            row = self.c._latest(H("claim", *head))
            if row is not None and row[0] != cr["bd"]:
                V.need(False, "this seat signed another copy of the paying head") if "payee_refused" in V.loose else \
                    self._keep("source", cr["bd"], piece)
                mem.note(H("notice", "one", slot, cr["bd"]), self._signed(row), piece)

            self._keep("took", cr["bd"], took)
            r = mem.claim(slot, cr["bd"], lambda s: b"", piece)
            if r[0] == "conflict" and "vouch_once" not in V.loose:
                self._saw_two(slot, r, cr["bd"], piece, took)
                raise Refused("this seat vouched for another body of the paying head")
            prefix, share = "cnul", self._share("consume", msg, *sk)
        else:
            self._keep("took", cr["bd"], took)
            r = mem.claim(H("vhead", *head), cr["bd"], lambda s: b"", piece)
            if r[0] == "conflict":
                self._saw_two(slot, r, cr["bd"], piece, took)
                raise Refused("the payer's head is already spent by another body")
            self._guard("I2", "vouched", head, cr["bd"], "vouch for a head")
            prefix, share = "nul", self._share("approve", msg, *sk)

        row = lambda g: H(prefix, cr["nul"]) if g == 0 else H("gen", H(prefix, cr["nul"]), g)
        uses = [*path, binding]
        for g, bnd in enumerate(uses):
            r = mem.claim(row(g), H("consume", acc, bnd), lambda s: share if bnd == binding else b"")
            V.need(r[0] != "conflict", "credit already consumed", "credit_once")
        V.need(mem.lookup(row(len(uses))) is None, "credit freed for a later payment of that head")
        guard, who = getattr(self.c, "guard", None), ("signer" if signer else "verifier", cr["nul"])
        if path and guard is not None and self.c.behavior == "honest":
            guard._move(who, (acc, binding), lambda held: held in {repr((acc, q)) for q in path})
        else:
            self._guard("I3", "used", who, (acc, binding), "let a credit be used")
        return share

    def sign(self, b, link, gone=None):

        self._awake()
        c, V, P, R = self.c, self.V, self.V.P, self.V.roster
        d = read_sign(V, b, link, "sign", c.batch.verify, self._placed("sign", link))
        body, old = d["body"], d["body"]["old_head"]
        V.need(self._at(old, "sign"), "not a signer of this head")
        pl = places(V, old, "sign")
        me = pl.index(c.seat)
        sk = c._sk(key_ep(V, old, body["new_head"]["epoch"]))

        def answer(serial):
            serial = serial if c.behavior == "rotten" else 0
            return self._share("sign", d["st"], key_ep(V, old, body["new_head"]["epoch"]), old) + bytes([me]) + serial.to_bytes(8, "big") + \
                sk.sign(own_msg(d["st"], c.seat, serial)).signature
        if c.behavior == "rotten":
            return answer(10 ** 9 + c.calls)
        ne, now = body["new_head"]["epoch"], R.current()
        own = own_hard(V, old, d["bd"], d)
        crossed = sum(1 for h in own if ne < h <= now)
        V.need(now - crossed - P.epoch_grace <= ne <= now, "the new head does not carry the current epoch (or the one before)")
        V.need(not any(ne < h <= now for h in R.hard_epochs if h not in own), "the new head is dated before a burn")
        ask_of = pl[:me]
        if gone is not None and getattr(P, "actual_skips", False):
            V.need(type(gone) is bytes and len(gone) <= len(pl) and list(gone) == sorted(set(gone)) and
                   all(i < len(pl) for i in gone), "a list of places gone that does not read")
            ask_of = [pl[i] for i in gone if i < me]
        for s in ask_of:
            got = self.net.skip(s, c._skip_ask(old, key_ep(V, old, body["new_head"]["epoch"]) if rotating(V) else None)(s))
            ev = self._skip_proves(got, s, d) if got else None
            if ev and read_opening(Cut(ev[2:]))["st"] not in [g["st"] for g in d["dead"]]:
                raise Refused("an earlier place holds a conflicting signature", evidence=("conflict2", ev, None))
        req = Certificate(body, {}, [], None, None, None, d["owner"])
        row = c.mem.lookup(H("claim", old["account"], old["index"]))
        if row is not None and row[0] != d["bd"]:
            raise Refused("this head is already spent by another body", evidence=(row[0], row[1], row[2], row[3], c.seat))
        self._keep("request", d["bd"], b)
        with c.slock:
            V.need(not any(ne < h <= R.current() for h in R.hard_epochs if h not in own), "the new head is dated before a burn")
            out = c._reserve_and_claim(req, old, body, d["bd"], [], None, answer)
        self._guard("I1", "signed", (old["account"], old["index"]), d["bd"], "sign for a head")
        self._guard("I4", "fate", d["binding"], "sign", "decide the fate of a transition")
        return x(out["sig"])

    def fill(self, b, link, *rest):

        node = rest[-1] if rest else None
        self._awake()
        c, V, P, R = self.c, self.V, self.V.P, self.V.roster
        d = read_sign(V, b, link, "sign", c.batch.verify, lambda ref, what: self._admit(ref, what, "fill", link))
        body, old = d["body"], d["body"]["old_head"]
        pl = places(V, old, "sign")
        V.need(type(node) is str and node in pl and c.seat not in pl and c.seat not in places(V, old, "accept"),
               "strike: not a replacement for a place of this head")
        si = stand_ins(V, old, "sign", d["st"]).get(node)
        V.need(si is not None and si[0] == c.seat, "strike: not this place's replacement for this payment (R)")
        c._replacing(old, pl, d["bd"], node, body)
        me = pl.index(node)
        sk = c._sk(R.strike_book.repe(core.head_digest(old), node))

        def answer(serial):
            return self._share("sign", d["st"], R.strike_book.repe(core.head_digest(old), node)) + bytes([me]) + (0).to_bytes(8, "big") + \
                sk.sign(own_msg(d["st"], c.seat, 0)).signature
        if c.behavior == "rotten":
            return answer(0)
        ne, now = body["new_head"]["epoch"], R.current()
        own = own_hard(V, old, d["bd"], d)
        crossed = sum(1 for h in own if ne < h <= now)
        V.need(now - crossed - P.epoch_grace <= ne <= now, "the new head does not carry the current epoch (or the one before)")
        V.need(not any(ne < h <= now for h in R.hard_epochs if h not in own), "the new head is dated before a burn")
        req = Certificate(body, {}, [], None, None, None, d["owner"])
        self._keep("request", d["bd"], b)
        with c.slock:
            out = c._reserve_and_claim(req, old, body, d["bd"], [], None, answer)
        return x(out["sig"])

    def _skip_proves(self, got, seat, d):

        try:
            c, ref = Cut(got), ref_of(d["body"]["old_head"])
            o, bd, outs, own, sig, gone = read_opening(c), c.take(32), c.take(32), c.take(73), c.take(64), c.take(32)
            c.end()
            if o["ref"] != ref or o["made"] != made(bd, outs) or bd == d["bd"] or own_ok(self.V, ref, o["st"], own, o["epoch"]) != seat:
                return None
            if "skip_owner" not in self.V.loose:
                d["vk"].verify(owner2(ref, bd, o["st"], gone), sig)
            return bytes([VER, 3]) + got[:c.i - 233] + own
        except BAD:
            return None

    def skip(self, ask):

        self._awake()
        try:
            ref = ref_of(ask["head"])
        except (KeyError, TypeError):
            return None
        if self.c.behavior == "rotten" or not self.c._skip_ask_ok(ask, ref["account"], ref["index"]):
            return None
        row = self.c.mem.lookup(H("claim", ref["account"], ref["index"]))
        cert = core.deser(row[3]) if row is not None else None
        if cert is None or len(row[2]) != 169 or ref_of(cert.body["old_head"]) != ref:
            return None
        return opening(cert.body) + row[0] + outs_hash([leaf(o) for o in cert.body["outputs"]]) + row[2][96:] + \
            x(cert.owner["sig"]) + x(cert.owner["gone"])

    def accept(self, b, link):
        self._awake()
        c, V = self.c, self.V
        d = read_accept(V, b, link, c.batch.verify, self._placed("accept", link))
        body, old = d["body"], d["body"]["old_head"]
        V.need(self._at(old, "accept"), "not a verifier of this head")
        return self._accept(d, b)

    def fill_accept(self, b, link, node):

        self._awake()
        c, V = self.c, self.V
        V.need(getattr(V.P, "strike_verifier", False), "strike: Params.strike_verifier is off")
        d = read_accept(V, b, link, c.batch.verify, lambda ref, what: self._admit(ref, what, "fill_accept", link))
        old = d["body"]["old_head"]
        vp, held = places(V, old, "accept"), set(places(V, old, "sign")) | set(places(V, old, "accept"))
        V.need(type(node) is str and node in vp and c.seat not in held, "strike: not a replacement for a verifier place of this head")
        si = stand_ins(V, old, "accept", d["st"]).get(node)
        V.need(si is not None and si[0] == c.seat, "strike: not this place's replacement for this payment (R)")
        c._replacing(old, vp, d["bd"], node, d["body"])
        return self._accept(d, b, V.roster.strike_book.repe(core.head_digest(old), node))

    def _accept(self, d, b, rep=None):
        c, V = self.c, self.V
        body, old = d["body"], d["body"]["old_head"]
        share = self._share("accept", d["st"], *((rep, None) if rep is not None else (key_ep(V, old, body["new_head"]["epoch"]), old)))
        if c.behavior == "rotten":
            return share
        book = getattr(V.roster, "strike_book", None) if getattr(V.P, "strike", False) else None
        have = None if book is None else book.paid.get(core.head_digest(old))
        V.need(have is None or have == d["bd"], "strike: this head is recorded paid for another body (O)")
        c._dates_ok(Certificate(body, {}, []))
        k = Cut(b)
        k.take(k.num())
        piece = bytes([VER, 1]) + opening(body) + k.take(96 + V.nb)
        fate, head = H("fate", d["binding"]), (old["account"], old["index"])
        row = c.mem.lookup(fate)
        V.need(row is None or row[0] == b"accept", "this place has abandoned the transition")
        self._keep("accepted", d["bd"], b)
        r = c.mem.claim(H("vhead", *head), d["bd"], lambda s: b"", piece)
        if r[0] == "conflict":
            self._saw_two(core.vouch_key(old), r, d["bd"], piece)
            raise Refused("the payer's head is already spent by another body", evidence=("conflict2", r[4], piece))
        self._guard("I2", "vouched", head, d["bd"], "vouch for a head")
        V.need(c.mem.claim(fate, b"accept", lambda s: b"")[0] != "conflict", "this place has abandoned the transition")
        return share

    def copy(self, b, link):

        self._awake()
        k = read_copy(self.V, b)
        k["vk"].verify(grant_msg(k["until"], grant_at(k["reply"], k["ref"], k["bd"]), k["key"], grant_for(k["binding"], grant_head(k["ref"], k["bd"], k["salt"]))), k["sig"])
        self.V.need(owns(link, k["key"]), "the link's key is not the runner's")
        self.V.need(self.V.roster.current() <= k["until"], "the grant has ended")
        self.V.need(issued(self.V, k["ref"]) and (self._at(k["ref"], "accept") or self._at(k["ref"], "sign")), "not a seat of this head")
        self.V.need(self.V.seat_key(k["key"]), "the runner is no seat", "runner_seat")
        if self._kept("receipt", k["bd"]) is not None and "copy_again" not in self.V.loose:
            return
        with self._costly(link):
            self.V.need(receipt_ok(self.V, k["ref"], k["st"], k["rec"], k["epoch"]), "copy: receipt")
        self._keep("receipt", k["bd"], bytes(b))

    def here(self, b, link):

        self._awake()
        if not b:
            return b"\1"
        V, c, mem = self.V, self.c, self.c.mem
        k = Cut(b)
        kind, vkb, ref, ne = k.take(2), k.take(32), read_ref(k), k.num()
        bd, binding, salt, until, reply, key, sig = (k.take(q) for q in (32, 32, 32, 4, 32, 32, 64))
        k.end()
        V.need(kind in (LOOK_PAY, LOOK_QUIT) and core.account_of(vkb) == ref["account"] and issued(V, ref), NO)
        VerifyKey(vkb).verify(grant_msg(u4.unpack(until)[0], grant_at(reply, ref, bd), key, grant_for(binding, grant_head(ref, bd, salt))), sig)
        V.need(owns(link, key) and V.roster.current() <= u4.unpack(until)[0], NO)
        signer = self._at(ref, "sign")
        V.need(signer or self._at(ref, "accept"), NO)
        if c.behavior == "rotten":
            return b"\1"
        row = mem.lookup(H("claim" if signer else "vhead", ref["account"], ref["index"]))

        mine = "look_fate" in V.loose or mem.lookup(H("body-at", spent(ref), binding)) is not None
        gone = mine and (mem.lookup(H("fate", binding)) or [b""])[0] == b"abandon"
        if kind == LOOK_QUIT:
            return bytes([signer and (row is None or row[0] != bd)])
        now, own = V.roster.current(), own_hard(V, ref, bd) | use_hard(V, binding)
        dated = now - sum(1 for h in own if ne < h <= now) - V.P.epoch_grace - (0 if signer else V.P.fold_window) <= ne <= now and \
            not any(ne < h <= now for h in V.roster.hard_epochs if h not in own)
        return bytes([dated and (row is None or row[0] == bd) and not gone])

    def quit(self, b, link):

        self._awake()
        V, c = self.V, self.c
        d = read_quit(V, b, PEER)
        V.need(owns(link, d["key"]), "the link's key is not the runner's", "runner_link")
        V.need(self._at(d["ref"], "abandon"), "not a signer of this head")
        self._admit(d["ref"], d["bd"])
        if c.behavior != "rotten":

            c.mem.claim(H("body-at", spent(d["ref"]), d["binding"]), b"", lambda s: b"")
            c.abandon(d["body"], d["asks"])
        ke = key_ep(V, d["ref"], d["body"]["new_head"]["epoch"]) if bls_rot(V) else None
        return self._share("abandon", gone_msg(d["ref"], d["st"], d["binding"], ke), ke, d["ref"])

    def give(self, t, link):

        self._awake()
        V, mem = self.V, self.c.mem
        try:
            k = read_ticket(V, t)
            now = V.roster.current()
            V.need(owns(link, k["key"]) and now <= k["until"], NO)
            V.need(any(mem.lookup(H("gave", k["bd"], k["key"], now, i)) is None for i in range(ANSWERS_AN_EPOCH)), NO)
            copy, req, pack = (self._kept(q, k["bd"]) or b"" for q in ("receipt", "request", "accepted"))
            if copy[:2] != bytes([PEER, 5]):
                copy = b""
            req = req or (cut_accept(V, pack)[0] if pack else b"")
            if req:
                body = read_body(V, req)
                V.need(core.body_digest(body) == k["bd"] and ref_of(body["old_head"]) == k["ref"], NO)
                binding, salt, st, ke = core.binding_digest(body), salt_of(body), statement(body), body["new_head"]["epoch"]
            else:
                q = read_copy(V, copy)
                V.need(q["ref"] == k["ref"], NO)
                binding, salt, st, ke = q["binding"], q["salt"], q["st"], q["epoch"]
            V.need(k["for"] == grant_for(binding, grant_head(k["ref"], k["bd"], salt)), NO)
            row, mine = mem.lookup(H("claim", k["ref"]["account"], k["ref"]["index"])), b""
            fate, head = mem.lookup(H("fate", binding)), mem.lookup(H("vhead", k["ref"]["account"], k["ref"]["index"]))
            if pack and fate is not None and fate[0] == b"accept" and head is not None and head[0] == k["bd"]:
                try:
                    mine = self._share("accept", st, key_ep(V, k["ref"], ke), k["ref"])
                except Silent:
                    mine = b""
            elif row is not None and row[0] == k["bd"] and len(row[2]) == 169:
                mine = row[2]
            for i in range(ANSWERS_AN_EPOCH):
                if mem.claim(H("gave", k["bd"], k["key"], now, i), b"", lambda s: b"")[0] == "new":
                    return copy, req, pack, mine
        except BAD:
            pass
        raise Refused(NO)

    def also(self, body):

        self._awake()
        V, mem = self.V, self.c.mem
        body = json.loads(core.canon(body))
        old, bd = body["old_head"], core.body_digest(body)
        V.need(V.P.onepass_warm is not None and V.roster.current() >= V.P.onepass_warm, "the warm-up has not begun")
        V.need(not core.new_form(V.P, V.roster, old), "this head is spent in the new form")
        signer = self._at(old, "sign")
        V.need(signer or self._at(old, "accept"), "not a seat of this head")
        if self.c.behavior != "rotten":
            row = mem.lookup(H("claim" if signer else "vhead", old["account"], old["index"]))
            V.need(row is not None and row[0] == bd, NO)
            if not signer:
                row = mem.lookup(H("fate", core.binding_digest(body)))
                V.need(row is not None and row[0] == b"accept", NO)
        ke = core.key_epoch(V.P, V.roster, body) if bls_rot(V) else None
        return self._share("sign" if signer else "accept", statement(body), ke, old)

LOOK_PAY, LOOK_QUIT = bytes([PEER, 14]), bytes([PEER, 15])

def look_ask(kind, body, d):

    return kind + x(d["owner"]["vk"]) + ref_bytes(ref_of(body["old_head"])) + u4.pack(body["new_head"]["epoch"]) + core.body_digest(body) + \
        d["binding"] + salt_of(body) + d["grant"][4:8] + d["reply"] + d["key"] + d["grant"][8:]

def quit_request(req, asks):

    return bytes([VER, 12]) + asks + req

def read_quit(V, b, form):

    V.need(len(b) <= FRAME, "too long for any door")
    V.need(b[:2] == bytes([form, 12]) and b[66:68] == bytes([form, 1]), "a request to give up")
    asks, req = b[2:66], b[66:]
    read_tail(V, req)
    body, vkb, g = read_body(V, req), req[35:67], req[-72:]
    ref, bd, binding = ref_of(body["old_head"]), core.body_digest(body), core.binding_digest(body)
    V.need(ref["index"] > 0 and issued(V, ref) and core.new_form(V.P, V.roster, ref), "no such head")
    until, key = u4.unpack(g[4:8])[0], key_at(V, ref, u4.unpack(g[:4])[0], body["new_head"]["epoch"])
    rh = H("reply", req[3:35]) if form == VER else req[3:35]
    vk = VerifyKey(vkb)
    vk.verify(grant_msg(until, grant_at(rh, ref, bd), key, grant_for(binding, grant_head(ref, bd, salt_of(body)))), g[8:])
    vk.verify(core.abandon_msg(binding), asks)
    V.need(V.roster.current() <= until, "the grant has ended")
    return {"body": body, "ref": ref, "bd": bd, "binding": binding, "st": statement(body), "key": key,
            "reply": rh, "grant": g, "owner": {"vk": vkb.hex()}, "asks": {"vk": vkb.hex(), "sig": asks.hex()}}

def copy_packet(d, rec):

    return bytes([PEER, 5]) + opening(d["body"]) + d["bd"] + outs_hash([leaf(o) for o in d["body"]["outputs"]]) + d["binding"] + \
        salt_of(d["body"]) + x(d["owner"]["vk"]) + d["grant"][4:8] + d["reply"] + d["key"] + d["grant"][8:] + rec

COPY_REST = 4 * 32 + 32 + 4 + 32 + 32 + 64

def read_copy(V, b):
    c = Cut(b)
    V.need(c.take(2) == bytes([PEER, 5]), "copy")
    o = read_opening(c)
    o["bd"], outs, o["binding"], o["salt"] = (c.take(32) for _ in range(4))
    vk = c.take(32)
    o["until"], o["reply"], o["key"], o["sig"], o["rec"] = c.num(), c.take(32), c.take(32), c.take(64), c.take(V.rec)
    c.end()
    V.need(core.account_of(vk) == o["ref"]["account"], "copy: another owner")
    o["vk"] = VerifyKey(vk)
    V.need(o["made"] == made(o["bd"], outs), "copy: another body")
    return o

def read_body(V, b):

    P, c = V.P, Cut(b)
    nf = split(c.take(35)[2])[0]
    acc = core.account_of(c.take(32))
    old = {"account": acc, "index": c.num(), "epoch": c.num(), "beacon": c.take(32).hex(), "balance_c": c.take(48).hex(),
           "fee_credit_c": c.take(48).hex()}
    body = read_spend(V, c, old)
    body["folds"] = []
    if nf:
        s = b[c.i:]
        body["folds"] = [{"kind": "credit", "nul": H("credit", s[72:104], s[140]).hex(), "c": s[143:191].hex()}]
    return body

def ticket(V, owner, body, n, until, reply):

    ref, bd = ref_of(body["old_head"]), core.body_digest(body)
    return bytes([VER, 8]) + bytes(owner.verify_key) + u4.pack(ref["index"]) + u4.pack(ref["epoch"]) + x(ref["beacon"])[:3] + bd + \
        grant_for(core.binding_digest(body), grant_head(ref, bd, salt_of(body))) + reply + grant(V, owner, body, n, until, reply)

def passed_on(t):

    return bytes([PEER]) + t[1:109] + H("reply", t[109:141]) + t[141:]

def read_ticket(V, t):
    c = Cut(t)
    V.need(c.take(2) == bytes([PEER, 8]), NO)
    vkb = c.take(32)
    acc, index, epoch, few = core.account_of(vkb), c.num(), c.num(), c.take(3).hex()
    bd, what, reply, n, until, sig = c.take(32), c.take(32), c.take(32), c.num(), c.num(), c.take(64)
    c.end()
    mine = [q for q, a in V.roster.beacons.items() if a == acc and q[:6] == few]
    if len(mine) > 1:
        raise NotStored(NO)
    V.need(mine, NO)
    ref = {"account": acc, "index": index, "epoch": epoch, "beacon": mine[0]}
    V.need(issued(V, ref), NO)
    keys = keys_now(V, ref, n)
    key = keys[0]
    if "ticket_owner" not in V.loose:
        for i, key in enumerate(keys):
            try:
                VerifyKey(vkb).verify(grant_msg(until, grant_at(reply, ref, bd), key, what), sig)
                break
            except BadSignatureError:
                if i == len(keys) - 1:
                    raise
    return {"ref": ref, "bd": bd, "for": what, "reply": reply, "until": until, "key": key, "grant": t[-72:]}

def taken_over(req, t):

    b, tail = (req[:-t["rec"]], req[-t["rec"]:]) if split(req[2])[0] else (req, b"")
    return b[:3] + t["reply"] + b[35:-72] + t["grant"] + tail

def read_tail(V, b):

    c = Cut(b)
    nf, nd, pold, cold = split(c.take(3)[2])
    c.take(32 + 168 + spend_len(V))
    if nf:
        read_credit(V, c, cold)
    c.take(36)
    c.take(32 * c.flag())
    take_rec(V, c, pold)
    for _ in range(nd):
        used = c.flag()
        read_gone(V, c)
        c.take(spend_len(V) * used)
    c.take(64 + 64 * nf + 72)
    c.end()

def regrant(V, owner, body, req, n, until, reply):

    return req[:3] + reply + req[3 + REPLY:-72] + grant(V, owner, body, n, until, reply)

class Runner(Seat):

    def run(self, b):
        self._awake()
        read_request(self.V, b, self.key(), "runner", self.c.batch.verify,
                     lambda ref, what: self._admit(ref, what, "run", self.key()))
        return self._finish(peer_form(b))

    def resume(self, t):

        self._awake()
        V, shown = self.V, passed_on(t)
        k, now = read_ticket(V, shown), V.roster.current()
        V.need(t[:1] == bytes([VER]) and owns(self.key(), k["key"]) and now <= k["until"], "this ticket is not for this seat")
        acc, mem = x(k["ref"]["account"]), self.c.mem
        rows = [[H("asked", acc, what, now, i) for i in range(most)] for what, most in ((k["bd"], ANSWERS_AN_EPOCH), (b"", TICKETS_AN_EPOCH))]
        if not mem.claim_each(rows):
            raise NotStored("asked too often in this epoch")
        reqs, packs, mine = [], [], {}
        for s, a, err in self.net.ask("give", places(V, k["ref"], "accept") + places(V, k["ref"], "sign"), shown, self.key()):
            if err is not None or type(a) is not tuple or len(a) != 4:
                continue
            copy, req, pack, own = a
            try:
                q = read_copy(V, copy) if copy else None
                if q and q["ref"] == k["ref"] and q["bd"] == k["bd"] and receipt_ok(V, q["ref"], q["st"], q["rec"], q["epoch"]):
                    return bytes([VER, 7]) + q["rec"]
            except BAD:
                pass
            mine[s] = own
            packs += [pack] if pack and pack not in packs else []
            reqs += [req] if req and req not in reqs else []
        why = None
        for req, pack in [(cut_accept(V, p)[0], p) for p in packs if self._cuts(p)] + [(r, None) for r in reqs]:
            try:
                return self._finish(taken_over(req, dict(k, rec=V.rec)), pack, mine)
            except (Silent, Stall) as e:
                why = e
            except BAD as e:
                why = why or NotStored(f"nothing found here holds: {getattr(e, 'why', e)}")
        raise why or NotStored("not found here")

    def _cuts(self, p):
        try:
            return bool(cut_accept(self.V, p))
        except BAD:
            return False

    def give_up(self, b):

        self._awake()
        V, me = self.V, self.key()
        d = read_quit(V, b, VER)
        V.need(owns(me, d["key"]), "the grant is not for this seat")
        pl = places(V, d["ref"], "abandon")
        if "look_quit" not in V.loose:
            self._look([(0, pl, V.P.n)], (), look_ask(LOOK_QUIT, d["body"], d))
        ke = d["body"]["new_head"]["epoch"] if bls_rot(V) else None
        got = self._gather((0, "quit", (bytes([PEER, 12]) + b[2:66] + peer_form(b[66:]), me)), pl, V.P.n,
                           self._shares(d["ref"], "abandon", gone_msg(d["ref"], d["st"], d["binding"], ke), ke=ke))
        return bytes([VER, 13]) + joined(pl, got)

    def _look(self, groups, have, ask):

        own = sorted({s for k, pl, _ in groups for s in pl if k != 1})
        rest = sorted({s for k, pl, _ in groups for s in pl if k == 1} - set(own))
        if "look_free" in self.V.loose:
            own, rest = [], sorted({*own, *rest})
        says = [q for seats, b in ((own, ask), (rest, b"")) if seats for q in self.net.ask("here", seats, b, self.key())]
        up = {s for s, a, err in says if err is None and a == b"\1"}
        busy = {s for s, a, err in says if err is None and a == b"\0"}
        for k, pl, need in groups:

            n = len((up | set(have) | (busy if k == 1 else set())) & set(pl))
            if n < need:
                raise Stall(f"round {k} not begun: {n} of the {need} needed are there and free to answer")
        return up

    def _gather(self, what, seats, need, check, have=None, via=None, door="fill", named=None):

        got, why = {}, []
        for s, a in (have or {}).items():
            try:
                if s in seats:
                    got[s] = check(s, a)
            except BAD:
                pass
        left = [s for s in seats if s not in got]
        while len(got) < need:
            now, left = left[:need - len(got)], left[need - len(got):]
            if not now:
                raise Stall(f"round {what[0]}: {len(got)} of the {need} needed" + (f": {why[-1]}" if why else ""))
            args = what[2] + ((named(now, got),) if named else ())
            asked = self.net.ask(what[1], now, *args) if not via else core.fanout(self.V.P, lambda s: self.net.call(
                via[s], door, *args, s) if s in via else self.net.call(s, what[1], *args), now)
            for s, a, err in asked:
                try:
                    if err is not None:
                        raise err
                    got[s] = check(s, a)
                except (*BAD, Silent) as e:
                    why.append(getattr(e, "why", str(e) or type(e).__name__))
                    if getattr(e, "evidence", None) is not None:
                        self.net.evidence.append(e.evidence)
        return got

    def _shares(self, ref, act, st, size=96, si=None, ke=None):
        def check(s, a):
            k = share_keys(self.V, ref, [s], ke)[0]
            ks = [k] + ([si[s][1]] if si and s in si else [])
            self.V.need(type(a) is bytes and len(a) == size and k is not None and
                        any(bls.verify(q, H(TAG[act], st), a[:96]) for q in ks), "a share that does not hold")
            return a
        return check

    def _finish(self, ask, pack=None, have=None):

        V, P, me = self.V, self.V.P, self.key()
        done = split(ask[2])[0] and len(ask) > V.rec and self._answered(ask)
        peer, round1 = (ask[:-V.rec], ask[-V.rec:]) if done else (ask, None)
        d = read_request(V, peer, me, "accept" if have else "sign", self.c.batch.verify)
        ref, st, cr = ref_of(d["body"]["old_head"]), d["st"], d["credit"]
        if round1 is not None and "stored_round1" not in V.loose and not both(V, cr["ref"], ("consume", "approve"), use_of(d), round1, use_key(d), d.get("use_ke")):
            round1 = None
        signers = None
        if pack is not None:
            try:
                _, signers, owns = cut_accept(V, pack)
                signers_ok(V, ref, st, signers, owns, d["body"]["new_head"]["epoch"])
            except BAD:
                signers = None
        up, first = set(), lambda seats: sorted(seats, key=lambda s: s not in up)
        si = stand_ins(V, ref, "sign", st)
        via = {s: r[0] for s, r in si.items()}
        sv = stand_ins(V, ref, "accept", st)
        vvia = {s: r[0] for s, r in sv.items()}
        ne = d["body"]["new_head"]["epoch"]
        share, took = self._shares(ref, "sign", st, 169, si, ne), self._shares(ref, "accept", st, si=sv, ke=ne)
        if cr is not None and round1 is None and d["path"]:
            book, us = struck_use(V, *use_key(d))
            if book is not None and book.paid.get(us) != d["binding"]:
                book.follow_onepass_use(peer, me)
        su = {act: stand_ins(V, cr["ref"], act, use_of(d), use_key(d)) for act in ("consume", "approve")} if cr is not None else {}
        uvia = {s: r[0] for t in su.values() for s, r in t.items()}

        def signed(s, a):
            share(s, a)
            V.need(own_ok(V, ref, st, a[96:], d["body"]["new_head"]["epoch"]) == s, "a signer's own statement that does not hold")
            return a

        def holds(s, a):
            try:
                return bool((signed if len(a) == 169 else took)(s, a))
            except BAD:
                return False
        if signers is None and "look_first" not in V.loose:
            groups = [(2, places(V, ref, "sign"), P.n), (3, places(V, ref, "accept"), P.u)]
            if cr is not None and round1 is None:
                groups += [(1, places(V, cr["ref"], "consume"), P.n), (1, places(V, cr["ref"], "approve"), P.u)]
            up = self._look(groups, {s for s, a in (have or {}).items() if a and holds(s, a)} | set(via) | set(vvia) | set(uvia),
                            look_ask(LOOK_PAY, d["body"], d))
            up |= set(via) | set(vvia) | set(uvia)
        if cr is not None and round1 is None:
            use, um, round1 = use_packet(d), use_of(d), b""
            for act, need in (("consume", P.n), ("approve", P.u)):
                pl = places(V, cr["ref"], act)
                vu = {s: r[0] for s, r in su[act].items()}
                round1 += joined(pl, self._gather((1, "use", (use, me)), first(pl), need, self._shares(cr["ref"], act, um, si=su[act], ke=d.get("use_ke")),
                                                  **({"via": vu, "door": "fill_use"} if vu else {})))
        ask = peer + (round1 or b"")
        pl = places(V, ref, "sign")
        if signers is None:
            kw = {"via": via} if via else {}
            if getattr(P, "actual_skips", False):
                def gone(now, got):
                    top = max(pl.index(s) for s in now)
                    return bytes(i for i, s in enumerate(pl) if i < top and s not in got and s not in now)
                kw["named"] = gone
            got = self._gather((2, "sign", (ask, me)), first(pl), P.n, signed, have, **kw)
            signers = joined(pl, {s: a[:96] for s, a in got.items()})
            owns = [got[s][96:] for s in pl if s in got]
        vp = places(V, ref, "accept")
        acc = self._gather((3, "accept", (u4.pack(len(ask)) + ask + signers + b"".join(owns), me)), first(vp), P.u,
                           took, have, **({"via": vvia, "door": "fill_accept"} if vvia else {}))
        rec = signers + joined(vp, acc)
        self.net.ask("copy", vp, copy_packet(d, rec), me)
        return bytes([VER, 7]) + rec

    def _answered(self, ask):

        try:
            Cut(ask).take(len(ask) - self.V.rec)
            read_tail(self.V, ask[:-self.V.rec])
            return True
        except BAD:
            return False

class Net:

    def __init__(self, lab):
        self.lab, self.V = lab, View(lab.P, lab.roster)
        self.bytes, self.calls, self.evidence, self.seats = {}, {}, [], {}
        if not (lab.P.hidden_amounts and lab.P.compact_proofs) or lab.P.pq_owner or lab.P.pq_seal or lab.P.stated_totals:
            raise Refused("the one-request form needs hidden amounts and the compact proof, and has no quantum-safe owner "
                          "keys or seals and no stated totals yet")

    def seat(self, s) -> Runner:
        c = self.lab.net.checkers[s]
        if s not in self.seats or self.seats[s].c is not c:
            self.seats[s] = Runner(self, c)
        return self.seats[s]

    DOORS = ("use", "sign", "accept", "copy", "give", "here", "quit", "fill", "fill_accept", "fill_use")

    def call(self, s, what, *a):
        if what not in self.DOORS:
            raise Refused("no such door")
        if any(isinstance(q, (bytes, bytearray)) and len(q) > FRAME for q in a):
            raise Refused("too long for any door")
        self.calls[what] = self.calls.get(what, 0) + 1
        self.bytes[what] = self.bytes.get(what, 0) + len(a[0]) + \
            (len(a[2]) if what in ("sign", "fill") and len(a) > 2 and isinstance(a[2], bytes) else 0)
        out = getattr(self.seat(s), what)(*a)
        self.bytes[what] += sum(len(q) for q in (out if type(out) is tuple else [out or b""]))
        return out

    def ask(self, what, seats, *a):
        return core.fanout(self.lab.P, lambda s: self.call(s, what, *a), seats)

    def skip(self, s, ask):
        self.calls["skip"] = self.calls.get("skip", 0) + 1
        try:
            return self.seat(s).skip(ask)
        except Exception:
            return None

    def number(self, s, epoch):
        return sorted(self.lab.roster.epochs[epoch]).index(s)

    def warm(self, cert):

        post_wires(self.lab.roster, cert.body)
        ref, st, rec = ref_of(cert.spent_head()), statement(cert.body), b""
        for act, need in (("sign", self.lab.P.n), ("accept", self.lab.P.u)):
            pl, got = places(self.V, ref, act), {}
            for s, a, err in core.fanout(self.lab.P, lambda s: self.seat(s).also(cert.body), pl):
                k = share_keys(self.V, ref, [s], core.key_epoch(self.lab.P, self.lab.roster, cert.body))[0]
                if err is None and k is not None and len(got) < need and bls.verify(k, H(TAG[act], st), a):
                    got[s] = a
            if len(got) < need:
                raise Stall(f"not ready for the new form: {len(got)} of {need} also signed")
            rec += joined(pl, got)
        return rec

class Credit:

    def __init__(self, V, pk):
        c = Cut(pk)
        kind = c.take(2)
        V.need(kind in (bytes([VER, 9]), bytes([VER, 10])), "payee packet")
        self.old = kind[1] - 9
        self.ref, self.bd, self.nh, self.dated = read_ref(c), c.take(32), c.take(32), c.num()
        self.k, self.n, wired = c.take(1)[0], c.take(1)[0], c.flag()
        V.need(self.k < self.n, "payee: place")
        self.out = {"c": c.take(48).hex(), "tag": c.take(32).hex(), "sealed": c.take(SEALED).hex()}
        self.rest = [c.take(32) for _ in range(self.n - 1)]
        self.w = c.take(32) if wired else b""
        self.rec, self.pk, self.claim = take_rec(V, c, self.old), bytes(pk), None
        c.end()
        md = made(self.bd, outs_hash(self.rest[:self.k] + [leaf(self.out)] + self.rest[self.k:]))
        self.st = stmt(self.ref, md, self.nh, self.dated, self.w)
        self.nul = H("credit", self.bd, self.k)
        self.body = {"old_head": self.ref, "outputs": [self.out if i == self.k else None for i in range(self.n)]}

    def digest(self):
        return self.bd

    def check(self, V, wallet):

        V.need(self.old or V.posted(self.w), "payee: wires not recorded")
        V.need(proven(V, self.ref, self.st, self.rec, self.old, self.w, self.dated), "payee: receipt")
        got = hidden.unseal(wallet.owner._signing_key, wallet.account, self.out)
        V.need(got is not None, "payee: not ours, or does not open")
        in_time(V, {"ref": self.ref, "dated": self.dated}, wallet.head["beacon"], V.roster.current())
        self.claim = got[2]
        return got

    def part(self):

        o = self.out
        return ref_bytes(self.ref) + self.bd + self.nh + u4.pack(self.dated) + bytes([self.k, self.n, bool(self.w)]) + \
            x(o["c"]) + x(o["tag"]) + H("sealed", x(o["sealed"])) + self.claim + b"".join(self.rest) + self.w

def payee_packet(body, rec, k=0, old=False):

    n, w, o = body["new_head"], wires_of(body), body["outputs"][k]
    return bytes([VER, 9 + old]) + ref_bytes(ref_of(body["old_head"])) + core.body_digest(body) + core.head_digest(n) + \
        u4.pack(n["epoch"]) + bytes([k, len(body["outputs"]), bool(w)]) + x(o["c"]) + x(o["tag"]) + x(o["sealed"]) + \
        b"".join(leaf(q) for i, q in enumerate(body["outputs"]) if i != k) + w + rec

STORE = 2

class Payer:

    def __init__(self, net, wallet, path):

        self.net, self.V, self.w = net, net.V, wallet
        self.db = sqlite3.connect(path, isolation_level=None)
        self.db.execute("pragma synchronous=full")
        self.db.execute("create table if not exists state(k text primary key, v text)")

        made_by = self.db.execute("pragma user_version").fetchone()[0]
        if made_by != STORE:
            if made_by or self.db.execute("select 1 from state limit 1").fetchone():
                raise Refused(f"this wallet's store is of version {made_by or 1}; this code reads version {STORE} only")
            self.db.execute(f"pragma user_version={STORE}")
        self.prev, st = None, self._get("state")
        if st is not None:
            self._load(st)

    def _get(self, k):
        r = self.db.execute("select v from state where k=?", (k,)).fetchone()
        return json.loads(r[0]) if r and r[0] else None

    def _put(self, **kv):
        with self._alone():
            self._set(**kv)

    def _set(self, **kv):
        for k, v in kv.items():
            self.db.execute("insert or replace into state values(?,?)", (k, json.dumps(v) if v is not None else ""))

    @contextlib.contextmanager
    def _alone(self):

        self.db.execute("begin immediate")
        try:
            yield
            self.db.execute("commit")
        except BaseException:
            self.db.execute("rollback")
            raise

    def _load(self, st, last=None):
        o = lambda q: hidden.Opening(q[0], hidden.zk.scal(x(q[1])))
        self.prev = {"made": x(st["made"]), "epoch": st["pe"], "wires": x(st["wires"]), "rec": x(st["rec"]),
                     "old": st.get("old", False)}
        self.w.head, self.w.bal_open, self.w.fc_open, self.w.last = st["head"], o(st["bal"]), o(st["fc"]), last

    @staticmethod
    def _state(body, rec, bal, fc, old=False):
        return {"head": body["new_head"], "bal": bal, "fc": fc, "made": made_of(body).hex(), "pe": body["old_head"]["epoch"],
                "wires": wires_of(body).hex(), "rec": rec.hex(), "old": old, "dead": []}

    def _free_for(self, head):

        st = self._get("state")
        self.V.need(self.pending() is None and (st is None or st["head"]["index"] < head["index"] or st["head"] == head),
                    "not the payment that made this head")
        return st if st is not None and st["head"] == head else None

    def today(self, outputs=None, folds=()):

        V, P, R, w = self.V, self.V.P, self.V.roster, self.w
        o = lambda q: [q.v, q.r.to_le_bytes().hex()]
        op = lambda q: hidden.Opening(q[0], hidden.zk.scal(x(q[1])))
        with self._alone():
            t = self._get("today")
            if outputs is None:
                V.need(t is not None, "nothing to go on with")
            else:
                V.need(t is None, "a payment in today's form is under way")
                V.need(not core.new_form(P, R, w.head), "this head is spent in the new form")
                self._behind(w.head)
                self._free_for(w.head)
                last = w.last if w.last is not None and w.last.body["new_head"] == w.head else core.deser(x(self._get("last") or ""))
                V.need(last is not None and last.body["new_head"] == w.head, "the payment that made this head is missing")
                folds, epoch = w.fits(outputs or [], [w.claimed(f) for f in folds]), R.current()
                cert = w.build(outputs, folds, epoch=epoch)
                key, (body, nb, nf) = next((k, q) for k, q in w._hbuilt.items() if q[0] is cert.body)
                t = {"head": w.head, "bal": o(w.bal_open), "fc": o(w.fc_open), "last": core.ser(last.light()).hex(), "outputs": outputs,
                     "folds": core.ser(Certificate({}, {}, [], None, folds)).hex(), "epoch": epoch, "key": key, "body": body, "nb": o(nb), "nf": o(nf)}
                if "store_first" not in V.loose:
                    self._set(today=t)
        w.head, w.bal_open, w.fc_open, w.last = t["head"], op(t["bal"]), op(t["fc"]), core.deser(x(t["last"]))
        w._hbuilt = {t["key"]: (t["body"], op(t["nb"]), op(t["nf"]))}
        bd, same = core.body_digest(t["body"]), lambda q: q is not None and core.body_digest(q["body"]) == core.body_digest(t["body"])
        if t.get("cert"):
            cert = core.deser(x(t["cert"]))
        else:
            folds, epoch = core.deser(x(t["folds"])).folds, t["epoch"]
            V.need(core.body_digest(w.build(t["outputs"], folds, epoch=epoch).body) == bd, "not the payment that was stored")
            folds = [w.approvals(f, core.binding_digest(t["body"])) for f in folds]
            cert = w.collect(w.build(t["outputs"], folds, epoch=epoch))
            with self._alone():
                if same(self._get("today")):
                    self._set(today=dict(t, cert=core.ser(cert).hex()))
        w.advance(cert)
        w.acceptance(cert)
        if core.acceptance_ok(P, R, cert) is not None:
            raise Stall("certified, but not accepted yet: go on with it later")
        with self._alone():
            if same(self._get("today")):
                self._set(**{"today": None, "handoff": {"cert": core.ser(cert.light()).hex(), "bal": t["nb"], "fc": t["nf"]}},
                          **({"packet:" + bd.hex(): {"cert": core.ser(cert).hex(), "payee": [q["payee"] for q in t["outputs"]]}} if t["outputs"] else {}))
        return cert

    def _behind(self, head):
        q = self._get("handoff")
        q = q and core.deser(x(q["cert"])).body["new_head"]
        self.V.need(not q or q == head or q["index"] < head["index"], "another device has gone further")

    def ready(self, cert=None):

        o = lambda q: [q.v, q.r.to_le_bytes().hex()]
        with self._alone():
            if cert is None:
                h = self._get("handoff")
                self.V.need(h is not None, "nothing to go on from")
                cert = core.deser(x(h["cert"]))
            else:
                self.V.need(cert.body["new_head"] == self.w.head, "not the payment that made this head")
                self._behind(self.w.head)
                h = {"cert": core.ser(cert.light()).hex(), "bal": o(self.w.bal_open), "fc": o(self.w.fc_open)}
            self._free_for(cert.body["new_head"])
            self._set(handoff=h)
        try:
            rec, old = self.net.warm(cert), False
        except Stall:
            rec, old = cert_rec(self.V, cert), True
        with self._alone():
            if "ready_late" not in self.V.loose:
                self._behind(cert.body["new_head"])
            had, st = self._free_for(cert.body["new_head"]), self._state(cert.body, rec, h["bal"], h["fc"], old)
            if had is not None and "ready_again" not in self.V.loose:
                st = had if old and not had["old"] else dict(st, bal=had["bal"], fc=had["fc"], dead=had["dead"])
            self._set(state=st, last=h["cert"], **({"handoff": None} if self._get("handoff") == h else {}))
        self._load(st, cert)
        return x(st["rec"])

    def pending(self):
        return self._get("pending")

    def prepare(self, payee, amount, credit, runner, order=b"", lasts=4):

        with self._alone():
            return self._prepare(payee, amount, credit, runner, order, lasts)

    def _prepare(self, payee, amount, credit, runner, order, lasts):
        self.V.need(self.pending() is None, "a payment of this head is under way")
        st = self._get("state")
        self.V.need(st is not None, "no receipt yet for this head's own payment")
        self.V.need(self._get("today") is None, "a payment in today's form is under way")
        self._behind(st["head"])
        self._load(st, self.w.last if st["head"] == self.w.head else None)
        w, old = self.w, self.w.head
        dead = [{k: x(v) for k, v in g.items()} for g in st["dead"]]
        for g in dead:
            held = self._get("credit:" + g["nul"].hex()) if g["nul"] else None
            self.V.need(held is not None or not g["nul"], "the credit of the payment given up is missing from this store")
            self.V.need(held is None or (credit is not None and credit.nul == g["nul"]) or
                        self.V.roster.age(held["dated"], self.V.roster.current(), True) > self.V.P.fold_window,
                        "use the credit of the payment given up, or it is lost")
        dead = [dict(g, used=credit is not None and g["nul"] == credit.nul) for g in dead]
        folds = [] if credit is None else [{"kind": "credit", "cert_obj": credit, "out": credit.k}]
        body = w.build([{"payee": payee, "amount": amount, **({"order": order.hex()} if order else {})}], folds).body
        body = json.loads(core.canon(body))
        nb, nf = next((a, b) for q, a, b in w._hbuilt.values() if core.body_digest(q) == core.body_digest(body))
        reply, until = os.urandom(REPLY), self.V.roster.current() + lasts
        b = request(self.V, w.owner, body, self.prev, credit, self.net.number(runner, old["epoch"]), until, reply, dead)
        self.check(b, key_at(self.V, old, self.net.number(runner, old["epoch"]), body["new_head"]["epoch"]))
        more = (1 + 64 + 96 + self.V.nb + spend_len(self.V) * bool(folds)) * (len(dead) < DEAD)
        self.V.need(len(b) + more + QUIT_MORE <= SEND_MAX or "send_size" in self.V.loose, "too long for one send")
        o = lambda q: [q.v, q.r.to_le_bytes().hex()]
        self._set(pending={"body": body, "request": b.hex(), "bal": o(nb), "fc": o(nf), "runner": runner, "payee": payee,
                           "order": order.hex(), "credit": credit and {"pk": credit.pk.hex(), "dated": credit.dated}})
        return b

    def held(self):

        st = self._get("state")
        return [x(h["pk"]) for n in dict.fromkeys(g["nul"] for g in (st["dead"] if st else []) if g["nul"])
                if (h := self._get("credit:" + n)) is not None]

    def unconfirmed(self):

        return [(k[7:], json.loads(v)) for k, v in self.db.execute("select k, v from state where k like 'packet:%'")]

    def confirmed(self, name):
        self.db.execute("delete from state where k=?", ("packet:" + name,))

    def check(self, b, key):
        read_request(self.V, b, key, "runner")

    def ticket(self, runner, lasts=4):
        p = self.pending()
        return ticket(self.V, self.w.owner, p["body"], self.net.number(runner, p["body"]["old_head"]["epoch"]),
                      self.V.roster.current() + lasts, os.urandom(REPLY))

    def resend(self, runner, lasts=4):

        p = self.pending()
        return regrant(self.V, self.w.owner, p["body"], x(p["request"]), self.net.number(runner, p["body"]["old_head"]["epoch"]),
                       self.V.roster.current() + lasts, os.urandom(REPLY))

    def quit(self, runner, now=False, lasts=4):

        p, R = self.pending(), self.V.roster
        self.V.need(p is not None, "no payment is under way")
        self.V.need(now or R.current() > p["body"]["new_head"]["epoch"] + self.V.P.epoch_grace, "this payment can still be signed")
        self.V.need(len(self._get("state")["dead"]) < DEAD, "too many bodies of this head given up", "dead_room")
        asks = self.w.owner.sign(core.abandon_msg(core.binding_digest(p["body"]))).signature
        return quit_request(self.resend(runner, lasts), asks)

    def gave_up(self, reply):

        with self._alone():
            p, st = self.pending(), self._get("state")
            self.V.need(p is not None and reply[:2] == bytes([VER, 13]), "no such reply awaited")
            body = p["body"]
            g = {"st": statement(body), "binding": core.binding_digest(body), "part": bytes(reply[2:]), "spend": spend_bytes(body),
                 **({"ke": u4.pack(body["new_head"]["epoch"])} if bls_rot(self.V) else {})}
            self.V.need(gone_ok(self.V, ref_of(body["old_head"]), g), "too few signers gave it up")
            self.V.need(len(st["dead"]) < DEAD, "too many bodies of this head given up")
            nul = body["folds"][0]["nul"] if body["folds"] else ""
            st["dead"].append({**{k: v.hex() for k, v in g.items()}, "nul": nul})
            self._set(**{"state": st, "pending": None, **({"credit:" + nul: p["credit"]} if nul else {})})
        self.w._hbuilt = {}
        return p["credit"] and x(p["credit"]["pk"])

    def finish(self, reply):

        with self._alone():
            p = self.pending()
            self.V.need(p is not None and reply[:2] == bytes([VER, 7]), "no such reply awaited")
            body, rec = p["body"], bytes(reply[2:])
            self.V.need(receipt_ok(self.V, ref_of(body["old_head"]), statement(body), rec, body["new_head"]["epoch"]), "the receipt does not hold")
            st, pk = self._state(body, rec, p["bal"], p["fc"]), payee_packet(body, rec)
            self._set(**{"state": st, "pending": None, "packet:" + core.body_digest(body).hex(): {"pk": pk.hex(), "payee": p["payee"]},
                         **{"credit:" + f["nul"]: None for f in body["folds"]}})
        self._load(st)
        self.w._hbuilt = {}
        return pk

class Shop:

    def __init__(self, V, wallet, path):

        self.V, self.w = V, wallet
        self.db = sqlite3.connect(path, isolation_level=None)
        self.db.execute("pragma synchronous=full")
        self.db.execute("create table if not exists orders(no blob primary key, price int, goods text, to_ text, state text, "
                        "tries int default 0)")
        self.db.execute("create table if not exists credits(nul blob primary key, no blob, amount int, pk blob)")

    def issue(self, price, goods, to):
        no = os.urandom(32)
        self.db.execute("insert into orders values(?,?,?,?,'issued',0)", (no, price, goods, to))
        return no

    def state(self, no):
        return self.db.execute("select state from orders where no=?", (no,)).fetchone()[0]

    def take(self, pk):

        cr = Credit(self.V, pk)
        again = lambda: self.db.execute("select no, amount from credits where nul=?", (cr.nul,)).fetchone()
        if self.db.execute("select 1 from credits where nul=? and pk=?", (cr.nul, bytes(pk))).fetchone() or \
                "shop_again" in self.V.loose and again():
            return (*again(), False)
        v, r, nonce = cr.check(self.V, self.w)
        blind = r.to_le_bytes()
        row = next((q for q in self.db.execute("select no, price, state from orders") if
                    "order_bound" in self.V.loose or
                    nonce == hidden.order_claim(q[0], blind, cr.ref["account"], cr.ref["index"], cr.k)), None)
        self.db.execute("begin immediate")
        try:
            new = self.db.execute("insert or ignore into credits values(?,?,?,?)",
                                  (cr.nul, row and row[0], v, bytes(pk))).rowcount == 1
            pays = new and row is not None and v >= row[1] and self.db.execute(
                "update orders set state='paid' where no=? and state='issued'", (row[0],)).rowcount == 1
            self.db.execute("commit")
        except BaseException:
            self.db.execute("rollback")
            raise
        return (row and row[0], v, pays) if new else (*again(), False)

    def deliver(self, no, service, after_crash=False):

        goods, to, state, tries = self.db.execute("select goods, to_, state, tries from orders where no=?", (no,)).fetchone()
        was = state
        if state == "sending":
            if not after_crash:
                return state
            seen = service.sent(no) if "ask_delivery" not in self.V.loose else False
            if seen is None:
                return "a person decides"
            state = "paid" if seen is False else "gone"
        if state == "paid":
            if self.db.execute("update orders set state='sending', tries=tries+1 where no=? and state=? and tries=?",
                               (no, was, tries)).rowcount != 1:
                return self.state(no)
            service(no, goods, to)
            state = "gone"
        if state == "gone":
            self.db.execute("update orders set state='done' where no=?", (no,))
        return self.state(no)

class Mix:

    ROOM = 217
    MOST = 255

    def __init__(self, seed=None, lose=0.0):
        self.rnd, self.lose, self.sent = random.Random(seed), lose, []

    def send(self, what, b, pad=0):

        size = self.ROOM - 4
        n = max(pad, math.ceil(len(b) / size))
        if n > self.MOST or len(b) > 65535:
            raise Refused("too long for one send")
        msgs = [struct.pack(">BBH", i, n, len(b)) + b[i * size:(i + 1) * size].ljust(size, b"\0") for i in range(n)]
        self.sent.append((what, n))
        self.rnd.shuffle(msgs)
        got = {m[0]: m for m in msgs if self.rnd.random() >= self.lose}
        if len(got) < n:
            return None
        whole = b"".join(got[i][4:] for i in range(n))
        ln = struct.unpack(">H", got[0][2:4])[0]
        return whole[:ln]

    def count(self):
        return sum(n for _, n in self.sent)

SEND_MAX = Mix.MOST * (Mix.ROOM - 4)

def pay(net, payer, payee, amount, credit=None, runner=None, order=b"", mix=None, then=()):

    mix = mix or Mix(1)
    epoch = payer.w.head["epoch"]
    runner = runner or secrets.choice(sorted(net.lab.roster.epochs[epoch]))
    payer.prepare(payee, amount, credit, runner, order)
    return carry_on(net, payer, then, mix)

def give_up(net, payer, runner, mix=None, now=False):

    mix = mix or Mix(1)
    got = mix.send("give up", payer.quit(runner, now))
    reply = mix.send("given up", net.seat(runner).give_up(got)) if got is not None else None
    payer.V.need(reply is not None, "no answer came back")
    return payer.gave_up(reply), mix

def carry_on(net, payer, then=(), mix=None, again=False):

    mix, p, why = mix or Mix(1), payer.pending(), None
    payer.V.need(p is not None, "no payment is under way")
    runner, b = p["runner"], x(p["request"])

    def ask(s, what, b, pad=0):

        nonlocal why
        got = mix.send(what, b, pad)
        try:
            if got is None:
                return None
            reply = net.seat(s).resume(got) if what == "ticket" else net.seat(s).run(got)
        except Silent as e:
            why = e
            return None
        except (*BAD, Stall) as e:
            why, reply = e, bytes([VER, 10 if isinstance(e, NotStored) else 11])
        return mix.send("receipt" if reply[1:2] == b"\7" else "refusal", reply)

    def good(reply):
        return payer.finish(reply) if reply is not None and reply[1:2] == b"\7" else None

    def tries():
        if not again:
            yield ask(runner, "request", b, 14)
        for s in then:
            r = ask(s, "ticket", payer.ticket(s))
            yield r
            if r is None or r[1:2] == b"\x0a":
                yield ask(s, "request", payer.resend(s), 14)
    for reply in tries():
        try:
            pk = good(reply)
        except BAD as e:
            why, pk = e, None
        if pk is not None:
            return mix.send("to payee", pk), mix
    raise why or Stall("no receipt came back")
