from __future__ import annotations

import os
import struct

from nacl.exceptions import BadSignatureError
from nacl.signing import SigningKey, VerifyKey

from . import core, hidden, opening, zk

VERSION = 1
MAX_HOLDERS = 255
RULES = ("register", "cap", "escrow")

class OptInError(Exception):
    pass

def _h(tag: str, *parts: bytes) -> bytes:
    return hidden.h(tag, *parts)

def policy_digest(policy: dict) -> bytes:
    return _h("ecash2-optin-policy", hidden.canon(policy))

def optin_msg(policy: dict) -> bytes:

    return _h("ecash2-optin-owner", policy_digest(policy))

def holder_msg(policy: dict) -> bytes:

    return _h("ecash2-optin-holder", policy_digest(policy))

def withdraw_msg(account: str, pd: bytes, from_index: int) -> bytes:
    return _h("ecash2-optin-withdraw", account.encode(), pd, struct.pack(">Q", from_index))

def make_policy(account: str, holders: list, t: int, from_index: int, rules: dict | None = None,
                until_epoch: int | None = None, withdraw: bool = True) -> dict:

    return {"v": VERSION, "account": account, "holders": [bytes(h).hex() for h in holders], "t": t,
            "from_index": from_index, "until_epoch": until_epoch, "withdraw": withdraw,
            "rules": dict(rules or {}), "nonce": os.urandom(16).hex()}

def owner_sign(policy: dict, owner_sk: SigningKey) -> dict:
    return {"vk": bytes(owner_sk.verify_key).hex(), "sig": owner_sk.sign(optin_msg(policy)).signature.hex()}

def holder_sign(policy: dict, i: int, holder_sk: SigningKey) -> dict:
    return {"i": i, "sig": holder_sk.sign(holder_msg(policy)).signature.hex()}

def _hex32(x) -> bool:
    try:
        return type(x) is str and len(bytes.fromhex(x)) == 32
    except ValueError:
        return False

def policy_shape_why(p) -> str | None:
    if not isinstance(p, dict) or set(p) != {"v", "account", "holders", "t", "from_index", "until_epoch",
                                             "withdraw", "rules", "nonce"}:
        return "policy fields"
    if p["v"] != VERSION or not _hex32(p["account"]) or type(p["nonce"]) is not str or len(p["nonce"]) != 32:
        return "policy fields"
    hs = p["holders"]
    if not isinstance(hs, list) or not all(_hex32(h) for h in hs) or not 2 <= len(hs) <= MAX_HOLDERS:
        return "holders"
    if len(set(hs)) != len(hs):
        return "holders not distinct"
    if type(p["t"]) is not int or not 2 <= p["t"] <= len(hs):
        return "quorum must be at least 2 and at most the number of holders"
    if type(p["from_index"]) is not int or p["from_index"] < 1:
        return "from_index"
    if p["until_epoch"] is not None and type(p["until_epoch"]) is not int:
        return "until_epoch"
    if type(p["withdraw"]) is not bool:
        return "withdraw"
    r = p["rules"]
    if not isinstance(r, dict) or any(k not in RULES for k in r):
        return "unknown rule"
    if "register" in r and not _hex32(r["register"]):
        return "register rule"
    if "cap" in r:
        c = r["cap"]
        if not (isinstance(c, dict) and set(c) == {"amount", "window"} and type(c["amount"]) is int
                and 0 <= c["amount"] < 2 ** 63 and type(c["window"]) is int and c["window"] >= 1):
            return "cap rule"
    if "escrow" in r and r["escrow"] is not True:
        return "escrow rule"
    return None

class Registry:

    def __init__(self):
        self.live = {}
        self.ended = {}
        self.seen = set()

    def accept(self, optin: dict, cur_index: int) -> str | None:

        try:
            p, own, hsig = optin["policy"], optin["owner"], optin["holders"]
        except (KeyError, TypeError):
            return "opt-in fields"
        why = policy_shape_why(p)
        if why:
            return why
        if not isinstance(own, dict) or set(own) - {"vk", "sig", "ots"}:
            return "owner signature"
        w = core.owner_sig_ok(own, optin_msg(p), p["account"])
        if w == "key":
            return "not signed by the account's owner"
        if w:
            return "owner signature does not verify"
        pd = policy_digest(p)
        if pd in self.seen:
            return "this opt-in was already used"
        if p["from_index"] <= cur_index:
            return "an opt-in reaches only heads after the current one"
        if p["account"] in self.live:
            return "the account is already under a policy"
        agreed = set()
        if not isinstance(hsig, list):
            return "holder signatures"
        for a in hsig:
            try:
                i = a["i"]
                if type(i) is not int or not 1 <= i <= len(p["holders"]) or i in agreed:
                    return "holder signatures"
                VerifyKey(bytes.fromhex(p["holders"][i - 1])).verify(holder_msg(p), bytes.fromhex(a["sig"]))
            except (KeyError, TypeError, ValueError, BadSignatureError):
                return "a holder signature does not verify"
            agreed.add(i)
        if len(agreed) < p["t"]:
            return "fewer holders agreed than the quorum"
        self.live[p["account"]] = (p, pd)
        self.seen.add(pd)
        return None

    def withdraw(self, account: str, from_index: int, owner: dict, cur_index: int) -> str | None:
        ent = self.live.get(account)
        if ent is None:
            return "no policy"
        p, pd = ent
        if not p["withdraw"]:
            return "this policy does not allow withdrawal"
        if type(from_index) is not int or from_index <= cur_index or from_index <= p["from_index"]:
            return "a withdrawal reaches only heads after the current one"
        w = core.owner_sig_ok(owner, withdraw_msg(account, pd, from_index), account) \
            if isinstance(owner, dict) else "sig"
        if w:
            return "not signed by the account's owner" if w == "key" else "owner signature does not verify"
        self.ended.setdefault(account, []).append((p, from_index - 1))
        del self.live[account]
        return None

    def policy_at(self, account: str, index: int, epoch: int | None = None):

        ent = self.live.get(account)
        if ent and index >= ent[0]["from_index"] and _in_term(ent[0], epoch):
            return ent[0]
        for p, last in self.ended.get(account, []):
            if p["from_index"] <= index <= last and _in_term(p, epoch):
                return p
        return None

def _in_term(p: dict, epoch) -> bool:
    return p["until_epoch"] is None or epoch is None or epoch <= p["until_epoch"]

def holder_keys(policy: dict) -> list:
    return [bytes.fromhex(h) for h in policy["holders"]]

def seal_payment(policy: dict, name: bytes, openings: list) -> dict:

    out = {"name": name.hex(), "rec": opening.make_record(name, openings, holder_keys(policy), policy["t"])}
    reg = policy["rules"].get("register")
    if reg:
        out["reg"] = opening.make_record(name, openings, [bytes.fromhex(reg)], 1)
    return out

def escrow_name(policy: dict) -> bytes:
    return _h("ecash2-optin-escrow", bytes.fromhex(policy["account"]), policy_digest(policy))

def seal_escrow(policy: dict, owner_seed: bytes) -> dict:

    if len(owner_seed) != 32:
        raise OptInError("seed length")
    o = {"v": 0, "r": owner_seed.hex(), "acct": policy["account"], "n": escrow_name(policy).hex()}
    return opening.make_record(escrow_name(policy), [o], holder_keys(policy), policy["t"])

def escrow_open(policy: dict, rec: dict, sealed_shares: list, req_sk64: bytes) -> bytes:
    ops = opening.open_record(rec, sealed_shares, req_sk64)
    if len(ops) != 1 or ops[0]["acct"] != policy["account"] or ops[0]["n"] != escrow_name(policy).hex():
        raise OptInError("not this account's escrow")
    seed = bytes.fromhex(ops[0]["r"])
    if core.account_of(bytes(SigningKey(seed).verify_key)) != policy["account"]:
        raise OptInError("owner at fault: the escrowed key is not the account's")
    return seed

def cap_ok(policy: dict, paid: list, epoch: int, amount: int) -> bool:

    c = policy["rules"].get("cap")
    if c is None:
        return True
    lo = epoch - c["window"] + 1
    return sum(a for e, a in paid if lo <= e <= epoch) + amount <= c["amount"]

def keep_on(wallet) -> None:

    if getattr(wallet, "keep_openings", None) is None:
        wallet.keep_openings = {}

def openings_of(wallet, body: dict) -> list:

    oo = (getattr(wallet, "keep_openings", None) or {}).get(tuple(o["c"] for o in body.get("outputs", [])))
    if oo is None or len(oo) != len(body["outputs"]) or any(o.n is None or o.acct is None for o in oo):
        raise OptInError("the wallet kept no openings for this payment")
    return [{"v": o.v, "r": o.r.to_le_bytes().hex(), "acct": o.acct, "n": bytes(o.n).hex()} for o in oo]

def after_payment(wallet, registry: "Registry", cert, store: "RecordStore", epoch: int | None = None):

    body = cert.body
    oh = body["old_head"]
    p = registry.policy_at(oh["account"], oh["index"], epoch)
    if p is None:
        return None
    s = seal_payment(p, core.body_digest(body), openings_of(wallet, body))
    why = store.put(s)
    if why:
        raise OptInError(why)
    wallet.keep_openings.pop(tuple(o["c"] for o in body["outputs"]), None)
    return s

class RecordStore:

    def __init__(self):
        self.recs = {}

    def put(self, sealed: dict) -> str | None:
        try:
            nm, rec = sealed["name"], sealed["rec"]
            if rec["name"] != nm or opening.from_bytes(opening.to_bytes(rec)) is None:
                return "record"
        except (KeyError, TypeError, ValueError, opening.OpenError, zk.ZkError):
            return "record"
        self.recs[nm] = sealed
        return None

    def get(self, name: bytes):
        return self.recs.get(name.hex())

def holder_check(rec: dict, i: int, ed_sk64: bytes) -> bool:

    try:
        nm, j, s = opening.unpack_share(opening.unseal_by(ed_sk64, bytes.fromhex(rec["S"][i - 1])))
    except Exception:
        return False
    return nm.hex() == rec["name"] and j == i and opening.share_ok(rec, i, s)

def record_fits(policy: dict, rec: dict, name: bytes, n_out: int) -> str | None:

    try:
        b = opening.from_bytes(opening.to_bytes(rec))
    except (opening.OpenError, KeyError, TypeError, ValueError):
        return "record does not parse"
    if b["name"] != name.hex():
        return "record names another payment"
    if b["t"] != policy["t"] or len(b["S"]) != len(policy["holders"]):
        return "record is not sealed to this policy's quorum"
    m = (len(bytes.fromhex(b["E"])) - 40) // opening.OPEN_LEN
    if m != n_out:
        return "record and payment differ in outputs"
    return None

def audit(registry: Registry, bodies: list, store: RecordStore, epoch_of=None) -> list:

    bad = []
    for body in bodies:
        oh = body.get("old_head", {})
        acct, idx = oh.get("account"), oh.get("index")
        ep = epoch_of(body) if epoch_of else None
        p = registry.policy_at(acct, idx, ep) if acct is not None and idx is not None else None
        if p is None:
            continue
        name = core.body_digest(body)
        got = store.get(name)
        why = "no record" if got is None else record_fits(p, got["rec"], name, len(body.get("outputs", [])))
        if why is None and p["rules"].get("register") and "reg" not in got:
            why = "no registration"
        if why:
            bad.append((name.hex(), acct, idx, why))
    return bad

def _sum_points(outs: list):
    acc = zk.G * zk.ZERO
    for o in outs:
        acc = acc + hidden.pc(o["c"])
    return acc

def fact_ctx(ask_rows: list, limit: int) -> bytes:

    return _h("ecash2-optin-fact", hidden.canon(list(ask_rows)), struct.pack(">Q", limit))

def check_at_most(ctx: bytes, outs: list, limit: int, proof: bytes, bits: int = 63) -> bool:

    try:
        if type(limit) is not int or not 0 <= limit < 2 ** 63:
            return False
        C = zk.G * zk.sc(limit) - _sum_points(outs)
        return zk.range_verify(ctx, C, proof, bits)
    except (zk.ZkError, ValueError, TypeError, KeyError):
        return False

class Combiner:

    def __init__(self, ed_sk64: bytes):
        self.sk = ed_sk64
        self.vk = ed_sk64[32:]

    def answer_at_most(self, log: opening.Log, items: list, limit: int) -> bytes:

        if type(limit) is not int or not 0 <= limit < 2 ** 63 or not items:
            raise OptInError("limit")
        asks, tot_v, tot_r = [], 0, zk.ZERO
        for seq, rec, shares, outs in items:
            ask = log.ask(seq)
            if ask is None or ask["name"] != rec.get("name") or bytes.fromhex(ask["to"]) != self.vk:
                raise OptInError("no logged request for this record to this combiner")
            asks.append(ask)
            for o in opening.open_record(rec, shares, self.sk, outs):
                tot_v += o["v"]
                tot_r = tot_r + zk.scal(bytes.fromhex(o["r"]))
        if not 0 <= limit - tot_v < 2 ** 63:
            raise OptInError("the fact asked does not hold")
        return zk.range_prove(fact_ctx(asks, limit), limit - tot_v, zk.ZERO - tot_r)
