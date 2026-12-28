import hashlib
import json

from . import hidden as hd

KIND_LAPSE = "lapse"
KIND_RING = "ring"

def _h(tag: str, *parts) -> bytes:
    m = hashlib.sha256(tag.encode())
    for p in parts:
        b = p if isinstance(p, bytes) else json.dumps(p, sort_keys=True, separators=(",", ":")).encode()
        m.update(len(b).to_bytes(8, "big") + b)
    return m.digest()

WIRE_KEYS = ("account", "index", "outputs", "deadline")

def wire_fields(pw: dict) -> dict:

    out = {k: pw[k] for k in WIRE_KEYS}
    if "epoch" in pw:
        out["epoch"] = pw["epoch"]
    if "toll" in pw:
        out["toll"] = pw["toll"]
    return out

def wire_id(pw: dict) -> str:
    return _h("pending-wire", wire_fields(pw)).hex()

def wire_key_ok(P, pw: dict, now: int | None = None) -> str | None:

    if not getattr(P, "key_rotation", False):
        return None
    e, d = pw.get("epoch"), pw.get("deadline")
    if type(e) is not int or type(d) is not int or e < 0:
        return "a pending wire must name its key epoch (key rotation)"
    if now is not None and now >= 0 and e > now:
        return "a pending wire names a key epoch not yet begun"
    if d < e or d > e + max(P.epoch_grace - 1, 0):
        return "a pending wire's deadline runs past its key's two epochs"
    return None

def ring_nul(wid: str, o: int) -> str:

    return _h("ring-credit", wid, o).hex()

def post_pending(prof, old_head: dict, pay: list, deadline: int, epoch: int | None = None, toll: int | None = None):

    outs, opens = [], []
    for vk, acct, v in pay:
        if not 1 <= v <= prof.cap:
            raise ValueError("an output outside [1, cap]")
        C, r = hd.zk.commit(v)
        nonce = hd.zk.rand_scalar().to_le_bytes()
        outs.append({"tag": hd.payee_tag(acct, nonce), "c": hd.cx(C), "sealed": hd.seal(vk, v, r, nonce)})
        opens.append(hd.Opening(v, r))
    pw = {"account": old_head["account"], "index": old_head["index"], "outputs": outs, "deadline": deadline}
    if epoch is not None:
        pw["epoch"] = epoch
    if toll is not None:
        pw["toll"] = toll
    return pw, opens

def incoming(payee_sk64: bytes, account: str, ring: dict, i: int) -> list:

    got = []
    for (j, o), dst, _nonce in ring["links"]:
        if dst != i:
            continue
        out = ring["wires"][j]["outputs"][o]
        v, r, _ = hd.unseal(payee_sk64, account, out)
        got.append((ring_nul(wire_id(ring["wires"][j]), o), out["c"], hd.Opening(v, r)))
    return got

def ring_body(prof, ring: dict, i: int, old_head: dict, old_bal, old_fc, opens: list, payee_sk64: bytes, **kw):

    pw = ring["wires"][i]
    fixed = list(zip(pw["outputs"], opens))
    return hd.make_payment(prof, old_head, old_bal, old_fc, incoming(payee_sk64, pw["account"], ring, i), [], [],
                           fixed_outputs=fixed, **kw)

def ring_digest(ring: dict, bodies: list) -> bytes:

    return _h("ring", [wire_id(w) for w in ring["wires"]], ring["links"], [hd.body_digest(b).hex() for b in bodies])

def lapse_digest(pw: dict) -> bytes:
    return _h("lapse", wire_id(pw))

def ring_hidden(P) -> bool:

    return bool(getattr(P, "ring_hidden", False))

def open_output_ok(o) -> bool:
    return isinstance(o, dict) and set(o) == {"payee", "amount"} and type(o["payee"]) is str and \
        type(o["amount"]) is int and o["amount"] > 0

def hidden_output_ok(o) -> bool:
    return isinstance(o, dict) and set(o) == {"tag", "c", "sealed"}

def post_pending_open(old_head: dict, pay: list, deadline: int, cap: int | None = None,
                      epoch: int | None = None, toll: int | None = None) -> dict:

    outs = []
    for acct, v in pay:
        if type(v) is not int or v < 1 or (cap is not None and v > cap):
            raise ValueError("an output outside [1, cap]")
        outs.append({"payee": acct, "amount": v})
    pw = {"account": old_head["account"], "index": old_head["index"], "outputs": outs, "deadline": deadline}
    if epoch is not None:
        pw["epoch"] = epoch
    if toll is not None:
        pw["toll"] = toll
    return pw

def lapse_body(pw: dict, head: dict, new_epoch: int, extra: dict) -> dict:

    toll = pw["toll"]
    from_credit = min(head["fee_credit"], toll)
    new = {"account": head["account"], "index": head["index"] + 1, "balance": head["balance"] - (toll - from_credit),
           "fee_credit": head["fee_credit"] - from_credit, "epoch": new_epoch, "beacon": head["beacon"]}
    return {"old_head": dict(head), "new_head": new, "outputs": [], "folds": [], "fee": toll, **extra}

def incoming_open(ring: dict, i: int) -> list:

    return [(ring_nul(wire_id(ring["wires"][j]), o), ring["wires"][j]["outputs"][o]["amount"])
            for (j, o), dst, _n in ring["links"] if dst == i]

def ring_body_open(P, ring: dict, i: int, old_head: dict, new_epoch: int | None = None, extra: dict | None = None,
                   fee: int | None = None, new_balance: int | None = None):

    from .core import fee_for, H, canon
    pw = ring["wires"][i]
    ins = incoming_open(ring, i)
    outputs = [dict(o) for o in pw["outputs"]]

    form = False if getattr(P, "hidden_tiers", False) and not ring_hidden(P) else None
    fee = fee_for(P, outputs, form=form) if fee is None else fee
    cin, moved = sum(v for _n, v in ins), sum(o["amount"] for o in outputs)
    from_credit = min(old_head["fee_credit"], fee)
    bal = old_head["balance"] + cin - moved - (fee - from_credit) if new_balance is None else new_balance
    if bal < 0:
        raise ValueError("net position below zero")
    fc = old_head["fee_credit"] - from_credit
    if new_balance is not None:
        fc = old_head["balance"] + old_head["fee_credit"] + cin - moved - fee - bal
    new = {"account": old_head["account"], "index": old_head["index"] + 1, "balance": bal, "fee_credit": fc,
           "epoch": old_head["epoch"] if new_epoch is None else new_epoch, "beacon": old_head["beacon"]}
    ex = extra if extra is not None else {"epoch": old_head["epoch"], "roster": "", "places": H("places", canon([])).hex()}
    body = {"old_head": dict(old_head), "new_head": new, "outputs": outputs,
            "folds": [{"kind": "credit", "nul": n, "amount": v} for n, v in ins], "fee": fee, **ex}
    return body, [v for _n, v in ins]

def check_ring(P, ring: dict, bodies: list, proofs: list, now: int, rate=(1, 1), age=None) -> str | None:

    if not getattr(P, "ring_settle", False):
        return "ring settlement is off"
    try:
        return _check_ring(P, ring, bodies, proofs, now, rate, getattr(P, "compact_proofs", False), age)
    except (KeyError, TypeError, ValueError, IndexError, AttributeError) as e:
        return f"malformed ring ({type(e).__name__})"

def past_deadline(P, w: dict, now: int, age=None) -> bool:

    if getattr(P, "key_rotation", False) and age is not None and type(w.get("epoch")) is int and now >= 0:
        return age(w["epoch"], now) > w["deadline"] - w["epoch"]
    return now > w["deadline"]

def _check_ring(P, ring, bodies, proofs, now, rate, compact, age=None):
    wires, links = ring["wires"], ring["links"]
    k = len(wires)
    if k < 2 or len(bodies) != k or len(proofs) != k:
        return "a ring needs two wires or more and one body for each"
    hidden = ring_hidden(P)
    shape = hidden_output_ok if hidden else open_output_ok
    if not all(isinstance(w.get("outputs"), list) and w["outputs"] and all(shape(o) for o in w["outputs"])
               for w in wires):
        return f"a wire is not of the {'hidden' if hidden else 'open'} form this ring settles"
    if any(("profile" in b or "zk" in b) != hidden for b in bodies):
        return f"a body is not of the {'hidden' if hidden else 'open'} form this ring settles"
    if len({w["account"] for w in wires}) != k:
        return "an account appears twice in the ring"
    if any(past_deadline(P, w, now, age) for w in wires):
        return "a wire in the ring is past its deadline"
    if getattr(P, "key_rotation", False):
        for w in wires:
            why = wire_key_ok(P, w, now)
            if why:
                return why
        kes = {b["new_head"]["epoch"] for b in bodies}
        if len(kes) == 1:
            ke = next(iter(kes))
            if type(ke) is not int or any(ke < w["epoch"] or past_deadline(P, w, ke, age) for w in wires):
                return "a ring names an epoch outside a wire's life (posted epoch to deadline)"
    for w, b in zip(wires, bodies):
        if b["old_head"]["account"] != w["account"] or b["old_head"]["index"] != w["index"]:
            return "a body does not spend the slot its wire named"
        if b["outputs"] != w["outputs"]:
            return "a body's outputs are not the ones its wire posted"
    seen, into = set(), {i: {} for i in range(k)}
    for link in links:
        (j, o), dst, nonce = link
        if not (0 <= j < k and 0 <= dst < k and 0 <= o < len(wires[j]["outputs"])):
            return "a link names no output of the ring"
        if j == dst:
            return "a link from a wire to itself"
        if (j, o) in seen:
            return "an output is linked twice"
        seen.add((j, o))
        out = wires[j]["outputs"][o]
        if hidden:
            if not hd.claim_ok(out, wires[dst]["account"], nonce):
                return "a link's payee is not the account that folds it"
        elif out["payee"] != wires[dst]["account"] or nonce not in ("", None):
            return "a link's payee is not the account that folds it"
        into[dst][ring_nul(wire_id(wires[j]), o)] = out["c"] if hidden else out["amount"]
    val = "c" if hidden else "amount"
    for i, b in enumerate(bodies):
        got = {d["nul"]: d.get(val) for d in b["folds"] if d.get("kind") == "credit"}
        if len(got) != len(b["folds"]):
            return "a ring body folds something that is not a ring credit"
        if got != into[i]:
            return "a ring body's folds are not exactly the links into it"
    if hidden:
        for b, p in zip(bodies, proofs):
            why = hd.check(b, p, rate=rate, compact=compact, bal_bits=hd.hidden_bits_of(P))
            if why:
                return f"a ring body is refused: {why}"
    else:
        from .core import Proof
        for b in bodies:
            why = Proof.check(P, b, [d["amount"] for d in b["folds"]])
            if why:
                return f"a ring body is refused: {why}"
    return owners_ok(ring, bodies, P)

def body_auth_msg(body: dict) -> bytes:

    from .core import body_digest, owner_msg
    return owner_msg(body_digest(body))

def authorize(owner_sk, body: dict, P=None) -> dict:

    if hasattr(owner_sk, "owner_sign"):
        from .core import pay_value
        return owner_sk.owner_sign(body_auth_msg(body), pay_value(P if P is not None else owner_sk.P, body))
    return {"vk": bytes(owner_sk.verify_key).hex(), "sig": owner_sk.sign(body_auth_msg(body)).signature.hex()}

def lapse_auth_msg(pw: dict) -> bytes:

    from .core import owner_msg
    return owner_msg(lapse_digest(wire_fields(pw)))

def authorize_lapse(owner_sk, pw: dict) -> dict:

    if hasattr(owner_sk, "owner_sign"):
        return owner_sk.owner_sign(lapse_auth_msg(pw), None)
    return {"vk": bytes(owner_sk.verify_key).hex(), "sig": owner_sk.sign(lapse_auth_msg(pw)).signature.hex()}

def owners_ok(ring: dict, bodies: list, P=None) -> str | None:

    from .core import owner_sig_ok, pay_value
    floor = getattr(P, "pq_owner_from", None)
    auth = ring.get("auth")
    if not isinstance(auth, list) or len(auth) != len(bodies):
        return "K6: one owner authorization for each ring body"
    for i, (a, b) in enumerate(zip(auth, bodies)):
        why = owner_sig_ok(a, body_auth_msg(b), b["old_head"]["account"]) if isinstance(a, dict) else "sig"
        if why:
            return f"K6: ring body {i} is not authorized by its account's owner"
        if floor is not None and not a.get("ots") and pay_value(P, b) >= floor:
            return f"K6: ring body {i} reaches the quantum-resistant floor and needs the owner's hash signature"
    return None

class SlotSigner:

    def __init__(self):
        self.signed = {}

    def sign(self, slot: tuple, digest: bytes) -> bool:
        prior = self.signed.get(slot)
        if prior is not None and prior != digest:
            return False
        self.signed[slot] = digest
        return True
