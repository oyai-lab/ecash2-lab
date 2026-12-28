import hashlib
import json
from dataclasses import dataclass, replace

from nacl.bindings import crypto_sign_ed25519_pk_to_curve25519, crypto_sign_ed25519_sk_to_curve25519
from nacl.public import PrivateKey, PublicKey, SealedBox

from . import compact as cp, tollagg, zk

@dataclass(frozen=True)
class Profile:

    name: str
    toll: int
    cap: int
    out_bits: int
    open_fee: int = 1_000_000
    bands: tuple = ()
    bal_bits: int = 63

    band_out: bool = False

    fc_bits: "int | None" = None

BAL_BITS = (48, 63)
FC_BITS = (32, 48, 63)

def with_bits(prof: "Profile", bal_bits=63) -> "Profile":

    fc = None
    if isinstance(bal_bits, tuple):
        bal_bits, fc = bal_bits
        if fc not in FC_BITS or fc > bal_bits:
            raise ValueError("fee-credit width must be 32, 48 or 63, and no more than the balance width")
        fc = None if fc == bal_bits else fc
    if bal_bits not in BAL_BITS:
        raise ValueError("balance width must be 48 or 63")
    return prof if (prof.bal_bits, prof.fc_bits) == (bal_bits, fc) else replace(prof, bal_bits=bal_bits, fc_bits=fc)

def hidden_bits_of(P):

    fc, b = getattr(P, "fc_bits", None), getattr(P, "bal_bits", 63)
    return b if fc is None or fc == b else (b, fc)

def fc_w(prof: "Profile") -> int:

    return prof.fc_bits or prof.bal_bits

def in_units(prof: Profile, rate=(1, 1)) -> Profile:

    num, den = rate
    if num == den:
        return prof

    def up(x):
        return -(-x * den // num)
    return replace(prof, toll=up(prof.toll), cap=prof.cap * den // num, open_fee=up(prof.open_fee),
                   bands=apart(tuple((up(lo), hi * den // num) for lo, hi in prof.bands)))

def apart(bands):

    return tuple((lo, bands[k + 1][0] - 1 if k + 1 < len(bands) else hi) for k, (lo, hi) in enumerate(bands))

def table_cap_needed(prof: "Profile", band, n: int, tcap: int) -> int:

    if not tcap or not n:
        return 0
    top = band[1] if band else prof.cap
    return tcap if tcap < top else 0

def for_band(prof: "Profile", band) -> "Profile":

    if not (prof.band_out and band):
        return prof
    return replace(prof, out_bits=max(1, int(band[1]).bit_length()))

def band_bits(lo: int, hi: int) -> int:

    return max(1, (hi - lo).bit_length())

COIN = Profile("coin", toll=10, cap=10_000_000, out_bits=24)
BANKNOTE = Profile("banknote", toll=10, cap=1_000_000_000, out_bits=30,
                   bands=((10_000_000, 99_999_999), (100_000_000, 1_000_000_000)))

def h(tag: str, *parts: bytes) -> bytes:
    m = hashlib.sha512()
    for p in (tag.encode(),) + parts:
        m.update(len(p).to_bytes(4, "big"))
        m.update(p)
    return m.digest()[:32]

def canon(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()

def cx(C) -> str:
    return zk.pt_bytes(C).hex()

def pc(s) -> "zk.ak.G1Point":
    if type(s) is not str or len(s) != 2 * zk.PT:
        raise zk.ZkError("bad commitment field")
    return zk.pt(bytes.fromhex(s))

def neg(s):
    return zk.ZERO - s

ZERO_C = cx(zk.G * zk.ZERO)

def body_digest(body: dict) -> bytes:
    return h("hidden-body", canon(body))

def payee_tag(account: str, nonce: bytes) -> str:
    return h("payee-tag", account.encode(), nonce).hex()

def x_pk(ed_vk: bytes) -> PublicKey:
    return PublicKey(crypto_sign_ed25519_pk_to_curve25519(ed_vk))

def x_sk(ed_sk64: bytes) -> PrivateKey:
    return PrivateKey(crypto_sign_ed25519_sk_to_curve25519(ed_sk64))

PQ_MARK = b"\x01"
KEM_CT = 1088
SEAL_PAD = 192

def _kem():
    from kyber_py.ml_kem import ML_KEM_768
    return ML_KEM_768

def kem_keys(ed_sk64: bytes):

    seed = hashlib.sha512(b"ecash2-mlkem-768-seed" + bytes(ed_sk64)).digest()
    return _kem().key_derive(seed)

def _box_key(k: bytes, ct: bytes) -> bytes:
    return h("ecash2-pq-seal", k, ct)

def seal(payee, v: int, r, nonce: bytes) -> str:

    from nacl.secret import SecretBox
    msg = canon({"v": v, "r": r.to_le_bytes().hex(), "n": nonce.hex()})
    if isinstance(payee, tuple):
        vk, ek = payee
        msg = msg.ljust(SEAL_PAD, b" ")
        k, ct = _kem().encaps(ek)
        inner = PQ_MARK + ct + bytes(SecretBox(_box_key(k, ct)).encrypt(msg))
        return SealedBox(x_pk(vk)).encrypt(inner).hex()
    msg = msg.ljust(SEAL_PAD, b" ")
    return SealedBox(x_pk(payee)).encrypt(msg).hex()

def _open_sealed(payee_ed_sk64: bytes, sealed_hex: str, by_length: bool = True) -> bytes:
    from nacl.secret import SecretBox
    inner = SealedBox(x_sk(payee_ed_sk64)).decrypt(bytes.fromhex(sealed_hex))
    if inner[:1] == PQ_MARK and len(inner) > 1 + KEM_CT:
        ct = inner[1:1 + KEM_CT]
        _, dk = kem_keys(payee_ed_sk64)
        k = _kem().decaps(dk, ct)
        return SecretBox(_box_key(k, ct)).decrypt(inner[1 + KEM_CT:])
    if by_length and len(sealed_hex) != SEALED_OLD:
        raise ValueError("not the seal its length states")
    return inner

def unseal(payee_ed_sk64: bytes, account: str, out: dict, by_length: bool = True):

    try:
        o = json.loads(_open_sealed(payee_ed_sk64, out["sealed"], by_length))
        v, r, nonce = o["v"], zk.scal(bytes.fromhex(o["r"])), bytes.fromhex(o["n"])
    except Exception:
        return None
    if type(v) is not int or payee_tag(account, nonce) != out["tag"]:
        return None
    try:
        if cx(zk.commit(v, r)[0]) != out["c"]:
            return None
    except zk.ZkError:
        return None
    return v, r, nonce

def disclose_ok(out: dict, v: int, r_hex: str) -> bool:

    try:
        return cx(zk.commit(v, zk.scal(bytes.fromhex(r_hex)))[0]) == out["c"]
    except (zk.ZkError, ValueError, TypeError):
        return False

def claim_ok(source_out: dict, account: str, nonce_hex: str) -> bool:

    try:
        return payee_tag(account, bytes.fromhex(nonce_hex)) == source_out["tag"]
    except (ValueError, TypeError, KeyError):
        return False

def order_claim(order: bytes, blind: bytes, account: str, index: int, k: int) -> bytes:

    return h("order-claim", order, blind, bytes.fromhex(account), index.to_bytes(4, "big"), bytes([k]))

@dataclass
class Opening:
    v: int
    r: object
    n: bytes | None = None
    acct: str | None = None

def make_payment(prof: Profile, old_head: dict, old_bal: Opening, old_fc: Opening, credits: list, wires: list,
                 pay: list, fee: int | None = None, new_fc_value: int | None = None,
                 new_bal_value: int | None = None, extra: dict | None = None, epoch: int | None = None,
                 closing: bool = False, forge: bool = False, cap_each: bool = False, zero_out: bool = False,
                 band: tuple | None = None, fold_order: list | None = None, compact: bool = False,
                 orders: list | None = None, fixed_outputs: list | None = None, bal_bits: int = 63,
                 head_round: int | None = None, tcap: int = 0, open_credits: list | None = None,
                 toll_rule: tuple | None = None, toll_deal: tuple | None = None, pq_part=None):

    prof = with_bits(prof, bal_bits)
    if toll_deal is not None and toll_rule is None:
        raise zk.ZkError("a toll deal needs the hidden toll")
    if toll_rule is not None and fee is None:
        tot_pay = sum(v for _, _, v in pay) if fixed_outputs is None else sum(op.v for _, op in fixed_outputs)
        fee = toll_rule[0] - (-toll_rule[1] * tot_pay // toll_rule[2])
    open_credits = list(open_credits or ())
    fee = prof.toll if fee is None else fee
    opening = bool(old_head.get("genesis"))
    ins_v = old_bal.v + old_fc.v + sum(o.v for _, _, o in credits) + sum(a for _, a in wires) + \
        sum(a for _, a in open_credits)
    if fixed_outputs is not None and pay:
        raise zk.ZkError("fixed outputs and new outputs together")
    out_v = sum(v for _, _, v in pay) if fixed_outputs is None else sum(op.v for _, op in fixed_outputs)
    if new_fc_value is None:
        new_fc_value = prof.open_fee if opening else max(0, old_fc.v - fee)
    new_bal_v = ins_v - out_v - fee - new_fc_value if new_bal_value is None else new_bal_value
    if new_bal_v < 0:
        raise zk.ZkError("not enough to pay")
    if prof.bands and (pay or fixed_outputs) and band is None:
        fits = [b for b in prof.bands if b[0] <= out_v <= b[1]]
        if not fits:
            raise zk.ZkError("the total lies in no band")
        band = min(fits, key=lambda b: b[1] - b[0])
    nb_C, nb_r = zk.commit(new_bal_v)
    nf_C, nf_r = zk.commit(new_fc_value)
    outs, out_open = [], []
    for o, op in fixed_outputs or ():
        outs.append(dict(o))
        out_open.append(op)
    for i, (vk, acct, v) in enumerate(pay):
        C, r = zk.commit(v)
        nonce = zk.rand_scalar().to_le_bytes() if not (orders and orders[i]) else \
            order_claim(orders[i], r.to_le_bytes(), old_head["account"], old_head["index"], i)
        outs.append({"tag": payee_tag(acct, nonce), "c": cx(C), "sealed": seal(vk, v, r, nonce)})
        out_open.append(Opening(v, r, nonce, acct))
    new_head = {k: old_head[k] for k in ("account", "beacon", "epoch")}
    new_head.update({"index": old_head["index"] + 1, "balance_c": cx(nb_C), "fee_credit_c": cx(nf_C)})
    if epoch is not None:
        new_head["epoch"] = epoch
    if head_round is not None:
        new_head["round"] = head_round
    body = dict(extra or {})
    fee_C = fee_r = None
    if toll_rule is not None:
        fee_C, fee_r = zk.commit(fee)
    body.update({"old_head": old_head, "new_head": new_head, "fee": 0 if toll_rule is not None else fee,
                 "profile": prof.name, "outputs": outs,
                 "folds": [{"kind": "credit", "nul": n, "c": c} for n, c, _ in credits] +
                          [{"kind": "credit", "nul": n, "amount": a} for n, a in open_credits] +
                          [{"kind": "wire", "nul": n, "amount": a} for n, a in wires]})
    if fold_order is not None:
        by = {d["nul"]: d for d in body["folds"]}
        if sorted(fold_order) == sorted(d["nul"] for d in body["folds"]):
            body["folds"] = [by[x] for x in fold_order]
    banded = bool(prof.bands and outs)
    if banded:
        body["band"] = [band[0], band[1]]
        prof = for_band(prof, band)
    if fee_C is not None:
        body["fee_c"] = cx(fee_C)
    if toll_deal is not None:
        members, t_ = toll_deal
        body["toll_deal"] = tollagg.deal(tollagg.ctx_of(new_head["account"], new_head["index"], body["fee_c"]),
                                         fee, fee_r, members, t_)
    if pq_part is not None:
        pq_part(body, new_bal_v, new_fc_value)
    ctx = body_digest(body)
    if compact:
        tot_r = zk.ZERO
        for o in out_open:
            tot_r = tot_r + o.r
        figs = (out_open, out_v, tot_r, band if banded else None, Opening(new_bal_v, nb_r), Opening(new_fc_value, nf_r),
                old_fc, fee, opening)
        cheat = forge or cap_each or zero_out
        tk = {} if toll_rule is None else {"fee_r": fee_r, "toll_rule": toll_rule}
        full = _figures(prof, *figs, **tk)
        P = {"rp": _prove(ctx + b"compact", [(v if not cheat or 0 <= v < 2 ** b else 0, r, b) for v, r, b in full])}
        if cheat:
            P["alt"] = _prove(ctx + b"compact-alt", _figures(prof, *figs, forge, cap_each, zero_out, **tk))
        if closing:
            P["shrink"] = _prove(ctx + b"shrink", [(old_bal.v - new_bal_v - 1, old_bal.r - nb_r, prof.bal_bits)])
    else:
        P = _separate(prof, ctx, out_open, out_v, band if banded else None, new_bal_v, nb_r, new_fc_value, nf_r, old_bal,
                      old_fc, fee, opening, closing, forge, cap_each, zero_out, fee_r)
        if toll_rule is not None:
            floor, num, den, tb = toll_rule
            tr = zk.ZERO
            for o in out_open:
                tr = tr + o.r
            P["toll"] = zk.range_prove(ctx + b"toll", den * (fee - floor) - num * out_v,
                                       fee_r * zk.sc(den) - tr * zk.sc(num), tb).hex()
            if opening:
                P["toll_fee"] = zk.range_prove(ctx + b"toll_fee", fee, fee_r, prof.bal_bits).hex()
    tc = table_cap_needed(prof, band if banded else None, len(outs), tcap)
    if tc:
        if out_v > tc:
            raise zk.ZkError("the total is over the table cap")
        tot_r = zk.ZERO
        for o in out_open:
            tot_r = tot_r + o.r
        P["tcap"] = zk.range_prove(ctx + b"tcap", tc - out_v, neg(tot_r), 63).hex()
    ins_C = [pc(old_head["balance_c"]), pc(old_head["fee_credit_c"])] + [pc(c) for _, c, _ in credits] + \
        [zk.G * zk.sc(a) for _, a in wires] + [zk.G * zk.sc(a) for _, a in open_credits]
    ins_r = [old_bal.r, old_fc.r] + [o.r for _, _, o in credits] + [zk.ZERO for _ in wires] + \
        [zk.ZERO for _ in open_credits]
    outs_C = [pc(o["c"]) for o in outs] + [nb_C, nf_C] + ([fee_C] if fee_C is not None else [])
    outs_r = [o.r for o in out_open] + [nb_r, nf_r] + ([fee_r] if fee_C is not None else [])
    P["balance"] = zk.balance_prove(ctx, ins_C, outs_C, body["fee"], ins_r, outs_r).hex()
    return body, P, Opening(new_bal_v, nb_r), Opening(new_fc_value, nf_r), out_open

def _separate(prof, ctx, out_open, out_v, band, new_bal_v, nb_r, new_fc_value, nf_r, old_bal, old_fc, fee, opening,
              closing, forge, cap_each, zero_out, fee_r=None) -> dict:

    banded = band is not None
    P = {}
    P["out"] = [zk.range_prove(ctx + b"out" + bytes([i]), o.v - 1 if not zero_out or o.v >= 1 else 0, o.r,
                               prof.out_bits).hex() for i, o in enumerate(out_open)]
    if zero_out:
        P["out0"] = [zk.range_prove(ctx + b"out0" + bytes([i]), o.v, o.r, prof.out_bits).hex()
                     for i, o in enumerate(out_open)]
    tot_r = zk.ZERO
    for o in out_open:
        tot_r = tot_r + o.r
    top = band[1] if banded else prof.cap
    cap_v = top - out_v
    if banded:
        bb = band_bits(*band)
        P["band_hi"] = zk.range_prove(ctx + b"band_hi", cap_v if not cap_each or 0 <= cap_v < 2 ** bb else 0,
                                      neg(tot_r), bb).hex()
        P["band_lo"] = zk.range_prove(ctx + b"band_lo", out_v - band[0], tot_r, bb).hex()
    else:
        P["cap"] = zk.range_prove(ctx + b"cap", cap_v if not cap_each or cap_v >= 0 else 0, neg(tot_r), 63).hex()
    if cap_each:
        P["cap_each"] = [zk.range_prove(ctx + b"cap_each" + bytes([i]), top - o.v, neg(o.r), 63).hex()
                         for i, o in enumerate(out_open)]
    B = prof.bal_bits
    P["bal"] = zk.range_prove(ctx + b"bal", new_bal_v, nb_r, B).hex()
    F = fc_w(prof)
    P["fc"] = zk.range_prove(ctx + b"fc", new_fc_value, nf_r, F).hex()
    if opening:
        P["open"] = zk.range_prove(ctx + b"open", new_fc_value - prof.open_fee, nf_r, F).hex()
    else:
        drop = old_fc.v - new_fc_value
        fit = (lambda v: v if not forge or 0 <= v < 2 ** F else 0)
        P["fc_drop"] = zk.range_prove(ctx + b"fc_drop", fit(drop), old_fc.r - nf_r, F).hex()
        P["fc_use"] = zk.range_prove(ctx + b"fc_use", fit(fee - drop),
                                     nf_r - old_fc.r + (fee_r if fee_r is not None else zk.ZERO), F).hex()
    if closing:
        P["shrink"] = zk.range_prove(ctx + b"shrink", old_bal.v - new_bal_v - 1, old_bal.r - nb_r, B).hex()
    return P

def _figures(prof, outs, out_v, tot_r, band, bal, fc, old_fc, fee, opening, free_fc=False, cap_each=False,
             zero_out=False, fee_r=None, toll_rule=None) -> list:

    L = _figures_core(prof, outs, out_v, tot_r, band, bal, fc, old_fc, fee, opening, free_fc, cap_each, zero_out,
                      zk.ZERO if fee_r is None else fee_r)
    if toll_rule is None:
        return L
    floor, num, den, tb = toll_rule
    L.append((den * (fee - floor) - num * out_v, fee_r * zk.sc(den) - tot_r * zk.sc(num), tb))
    return L + ([(fee, fee_r, prof.bal_bits)] if opening else [])

def _figures_core(prof, outs, out_v, tot_r, band, bal, fc, old_fc, fee, opening, free_fc, cap_each, zero_out,
                  fee_r) -> list:
    L = [(o.v - (0 if zero_out else 1), o.r, prof.out_bits) for o in outs]
    top, bits = (band[1], band_bits(*band)) if band else (prof.cap, 63)
    if band:
        L.append((out_v - band[0], tot_r, bits))
    L += [(top - o.v, neg(o.r), 63) for o in outs] if cap_each else [(top - out_v, neg(tot_r), bits)]
    B, F = prof.bal_bits, fc_w(prof)
    L += [(bal.v, bal.r, B), (fc.v, fc.r, F)]
    if opening:
        return L + [(fc.v - prof.open_fee, fc.r, F)]
    drop = old_fc.v - fc.v
    return L + [(drop, old_fc.r - fc.r, F)] + ([] if free_fc else [(fee - drop, fc.r - old_fc.r + fee_r, F)])

def _points(prof, out_C, band, nb, nf, of, fee, opening, free_fc=False, cap_each=False, zero_out=False,
            FC=None, toll_rule=None) -> list:

    def g(x):
        return zk.G * zk.sc(x)
    L = _points_core(prof, out_C, band, nb, nf, of, g(fee) if FC is None else FC, opening, free_fc, cap_each,
                     zero_out)
    if toll_rule is None:
        return L
    floor, num, den, tb = toll_rule
    tot = zk.G * zk.ZERO
    for C in out_C:
        tot = tot + C
    L.append(((FC - g(floor)) * zk.sc(den) - tot * zk.sc(num), tb))
    return L + ([(FC, prof.bal_bits)] if opening else [])

def _points_core(prof, out_C, band, nb, nf, of, FEE, opening, free_fc, cap_each, zero_out) -> list:
    def g(x):
        return zk.G * zk.sc(x)
    tot = zk.G * zk.ZERO
    for C in out_C:
        tot = tot + C
    L = [(C if zero_out else C - zk.G, prof.out_bits) for C in out_C]
    top, bits = (band[1], band_bits(*band)) if band else (prof.cap, 63)
    if band:
        L.append((tot - g(band[0]), bits))
    L += [(g(top) - C, 63) for C in out_C] if cap_each else [(g(top) - tot, bits)]
    B, F = prof.bal_bits, fc_w(prof)
    L += [(nb, B), (nf, F)]
    if opening:
        return L + [(nf - g(prof.open_fee), F)]
    return L + [(of - nf, F)] + ([] if free_fc else [(FEE - (of - nf), F)])

def _widths(prof, n, band, opening, free_fc=False, cap_each=False, zero_out=False, toll_bits=None) -> list:
    bits = band_bits(*band) if band else 63
    B, F = prof.bal_bits, fc_w(prof)
    return [prof.out_bits] * n + ([bits] if band else []) + ([63] * n if cap_each else [bits]) + [B, F] + \
        ([F] if opening or free_fc else [F, F]) + \
        ([] if toll_bits is None else [toll_bits] + ([B] if opening else []))

def _prove(ctx: bytes, L: list) -> str:
    return cp.prove(ctx, [v for v, _, _ in L], [r for _, r, _ in L], [b for _, _, b in L]).hex()

def _holds(ctx: bytes, L: list, proofs: dict, key: str, verify=None) -> bool:
    p = proofs.get(key)
    return type(p) is str and (verify or cp.verify)(ctx, [C for C, _ in L], [b for _, b in L], bytes.fromhex(p))

HEAD_KEYS = {"account", "beacon", "epoch", "index", "balance_c", "fee_credit_c"}

LARGE = Profile("large", toll=10, cap=10_000_000_000, out_bits=34, bands=((1_000_000_001, 10_000_000_000),))

BANKNOTE_2800 = Profile("banknote_2800", toll=10, cap=2_800_000_000, out_bits=32,
                        bands=((10_000_000, 99_999_999), (100_000_000, 999_999_999), (1_000_000_000, 2_800_000_000)))

TIERS_2800 = Profile("tiers_2800", toll=10, cap=2_800_000_000, out_bits=32, band_out=True,
                     bands=((1, 9_999_999), (10_000_000, 99_999_999), (100_000_000, 999_999_999),
                            (1_000_000_000, 2_800_000_000)))
PROFILES = {p.name: p for p in (COIN, BANKNOTE, LARGE, BANKNOTE_2800, TIERS_2800)}
MAX_OUTPUTS = 16

SEALED_OLD, SEALED_KEM = 2 * (48 + SEAL_PAD), 2 * (48 + 1 + KEM_CT + 40 + SEAL_PAD)
SEALED_LENS = {SEALED_OLD, SEALED_KEM}

def exact_why(body: dict, proofs: dict, rate=(1, 1), compact: bool = False, bal_bits: int = 63,
              tcap: int = 0, toll_rule: tuple | None = None) -> str | None:

    prof, n = with_bits(in_units(PROFILES[body["profile"]], rate), bal_bits), len(body["outputs"])
    if n > MAX_OUTPUTS:
        return "bad output list"
    tb = body.get("band") if prof.bands and n else None
    tc = table_cap_needed(prof, tuple(tb) if isinstance(tb, list) and tuple(tb) in prof.bands else None, n, tcap)
    if isinstance(tb, list) and tuple(tb) in prof.bands:
        prof = for_band(prof, tuple(tb))
    if tc or "tcap" in proofs:
        p = proofs.get("tcap")
        if not tc or type(p) is not str or len(p) != 2 * zk.range_size(63):
            return "a proof the rules do not read, or one of the wrong length"
        proofs = {k: x for k, x in proofs.items() if k != "tcap"}
    if compact:
        return _exact_compact(body, proofs, prof, n, None if toll_rule is None else toll_rule[3]) or \
            _exact_fields(body)
    full, small = 2 * zk.range_size(63), 2 * zk.range_size(prof.out_bits)
    bw = 2 * zk.range_size(prof.bal_bits)
    fw = 2 * zk.range_size(fc_w(prof))
    want = {"bal": bw, "fc": fw, "balance": 2 * (zk.PT + zk.SC)}
    if toll_rule is not None:
        want["toll"] = 2 * zk.range_size(toll_rule[3])
        if body["old_head"].get("genesis") is True:
            want["toll_fee"] = bw
    if body["old_head"].get("genesis") is True:
        want["open"] = fw
    else:
        want.update(fc_drop=fw, fc_use=fw)
    if prof.bands and n:
        band = body.get("band")
        if not isinstance(band, list) or len(band) != 2 or tuple(band) not in prof.bands:
            return "a banknote payment must state one of the profile's bands"
        want.update(band_lo=2 * zk.range_size(band_bits(*band)), band_hi=2 * zk.range_size(band_bits(*band)))
    else:
        want["cap"] = full
    lists = {"out": small, "out0": small, "cap_each": full}
    for k, p in proofs.items():
        if k in lists:
            ok = isinstance(p, list) and len(p) == n and all(type(x) is str and len(x) == lists[k] for x in p)
        else:
            ok = type(p) is str and len(p) == (bw if k == "shrink" else want.get(k))
        if not ok:
            return "a proof the rules do not read, or one of the wrong length"
    return _exact_fields(body)

def _exact_compact(body, proofs, prof, n, toll_bits=None) -> str | None:

    opening, band = body["old_head"].get("genesis") is True, None
    if prof.bands and n:
        band = body.get("band")
        if not isinstance(band, list) or len(band) != 2 or tuple(band) not in prof.bands:
            return "a banknote payment must state one of the profile's bands"
    for k, p in proofs.items():
        if k == "rp":
            ok = [cp.proof_size(_widths(prof, n, band, opening, toll_bits=toll_bits))]
        elif k == "balance":
            ok = [zk.PT + zk.SC]
        elif k == "shrink":
            ok = [cp.proof_size([prof.bal_bits])]
        elif k == "alt":
            ok = [cp.proof_size(w) for w in (_widths(prof, n, band, opening, *f, toll_bits=toll_bits) for f in
                  ((True, False, False), (False, True, False), (False, False, True))) if sum(w) <= cp.MAXN]
        else:
            ok = []
        if type(p) is not str or len(p) not in [2 * x for x in ok]:
            return "a proof the rules do not read, or one of the wrong length"
    return None

def _exact_fields(body) -> str | None:
    for o in body["outputs"]:
        if len(o["tag"]) != 64 or len(o["sealed"]) not in SEALED_LENS:
            return "an output field of the wrong length"
    if any(len(d["nul"]) > 128 for d in body["folds"]):
        return "a fold name of the wrong length"
    return None

def exact_end(proofs: dict, cap_each: bool, zero_out: bool, free_fc: bool = False) -> str | None:
    if ("alt" in proofs and not (cap_each or zero_out or free_fc)) or \
            ("out0" in proofs and not zero_out) or ("cap_each" in proofs and not cap_each):
        return "a proof the rules do not read, or one of the wrong length"
    return None

def _rv(ctx: bytes, C, proofs: dict, key: str, bits: int, only=None) -> bool:
    p = proofs.get(key)
    return type(p) is str and zk.range_verify(ctx, C, bytes.fromhex(p), bits, only)

SAMPLED_KEYS = ("tcap", "out", "band_lo", "band_hi", "cap", "bal", "fc", "open", "fc_drop", "fc_use")

def sample_positions(proofs: dict) -> list:

    if not isinstance(proofs, dict):
        return []
    out = []
    for key in SAMPLED_KEYS:
        p = proofs.get(key)
        items = [(key.encode() + bytes([i]), q) for i, q in enumerate(p)] if key == "out" and isinstance(p, list) \
            else [(key.encode(), p)] if key != "out" else []
        for sfx, q in items:
            if type(q) is str and len(q) >= 2:
                try:
                    bits = int(q[:2], 16)
                except ValueError:
                    continue
                out.extend((sfx, i) for i in range(min(bits, 63)))
    return out

def check(body: dict, proofs: dict, any_fee: bool = False, free_fc: bool = False,
          dup_folds: bool = False, cap_each: bool = False, zero_out: bool = False, rate=(1, 1),
          compact: bool = False, verify=None, bal_bits: int = 63, rounds: bool = False, tcap: int = 0,
          toll_min: int = 0, sample=None, open_credits: bool = False,
          toll_rule: tuple | None = None, toll_deal: tuple | None = None) -> str | None:

    try:
        if toll_deal is not None:
            if toll_rule is None:
                return "a toll deal needs the hidden toll"
            if not tollagg.well_formed(body.get("toll_deal"), *toll_deal):
                return "the toll deal is not well formed"
        elif isinstance(body, dict) and "toll_deal" in body:
            return "a field the rules do not read"
        return _check(body, proofs, any_fee, free_fc, dup_folds, cap_each, zero_out, rate, compact, verify, bal_bits,
                      rounds, tcap, toll_min, sample, open_credits, toll_rule)
    except (zk.ZkError, KeyError, TypeError, ValueError, AttributeError) as e:
        return f"malformed ({type(e).__name__})"

def _check(body, proofs, any_fee=False, free_fc=False, dup_folds=False, cap_each=False, zero_out=False, rate=(1, 1),
           compact=False, verify=None, bal_bits=63, rounds=False, tcap=0, toll_min=0, sample=None, open_credits=False,
           toll_rule=None):
    if not isinstance(body, dict) or not isinstance(proofs, dict):
        return "malformed"
    so = (lambda sfx: None) if sample is None else (lambda sfx: sample.get(sfx, frozenset()))
    prof = PROFILES.get(body.get("profile"))
    if prof is None:
        return "unknown profile"
    prof = with_bits(in_units(prof, rate), bal_bits)
    if toll_min > prof.toll:
        prof = replace(prof, toll=toll_min)
    old, new = body["old_head"], body["new_head"]
    keys = (HEAD_KEYS, HEAD_KEYS | {"round"}) if rounds else (HEAD_KEYS,)
    if set(new) not in keys or set(old) - {"genesis"} not in keys:
        return "head has the wrong fields"
    if toll_rule is not None:
        if free_fc or body.get("fee") != 0 or type(body.get("fee_c")) is not str:
            return "a private tier's toll is committed, never in the clear"
    elif "fee_c" in body:
        return "a field the rules do not read"
    elif type(body["fee"]) is not int or not (0 <= body["fee"] <= prof.toll if any_fee else body["fee"] == prof.toll):
        return "fee is not the profile's toll"
    if new["index"] != old["index"] + 1 or any(new[k] != old[k] for k in ("account", "beacon")) or \
            new["epoch"] < old["epoch"]:
        return "the new head does not follow the old head"
    opening = old.get("genesis") is True
    if "genesis" in old and not opening:
        return "head has the wrong fields"
    if opening and (old["balance_c"] != ZERO_C or old["fee_credit_c"] != ZERO_C or old["index"] != 0):
        return "a genesis head holds nothing"
    outs, folds = body["outputs"], body["folds"]
    if not isinstance(outs, list) or len(outs) > MAX_OUTPUTS or not isinstance(folds, list):
        return "bad output list"
    for o in outs:
        if not isinstance(o, dict) or set(o) != {"tag", "c", "sealed"} or type(o["tag"]) is not str or \
                type(o["sealed"]) is not str:
            return "bad output"
    for d in folds:
        if not isinstance(d, dict) or d.get("kind") not in ("credit", "wire") or type(d.get("nul")) is not str:
            return "bad fold"
        if d["kind"] == "credit" and set(d) != {"kind", "nul", "c"} and not (
                open_credits and set(d) == {"kind", "nul", "amount"} and type(d["amount"]) is int and
                0 < d["amount"] < 2 ** 63):
            return "bad fold"
        if d["kind"] == "wire" and (set(d) != {"kind", "nul", "amount"} or type(d["amount"]) is not int or
                                    not 0 < d["amount"] < 2 ** 63):
            return "bad fold"
    if not dup_folds and len({d["nul"] for d in folds}) != len(folds):
        return "a fold appears twice"
    banded = bool(prof.bands and outs)
    band = body.get("band")
    if banded and (not isinstance(band, list) or len(band) != 2 or tuple(band) not in prof.bands):
        return "a banknote payment must state one of the profile's bands"
    if not banded and "band" in body:
        return "this payment states a band it cannot have"
    if banded:
        prof = for_band(prof, tuple(band))
    ctx = body_digest(body)
    tc = table_cap_needed(prof, band if banded else None, len(outs), tcap)
    if tc or "tcap" in proofs:
        tot = zk.G * zk.ZERO
        for o in outs:
            tot = tot + pc(o["c"])
        if not tc or not _rv(ctx + b"tcap", zk.G * zk.sc(tc) - tot, proofs, "tcap", 63, so(b"tcap")):
            return "the payment's total is over the table cap"
    pre = _pcs_compact(body) if compact else None
    out_C = pre[0] if pre else [pc(o["c"]) for o in outs]
    if compact:
        nb, nf, of = pre[1] if pre else (pc(new["balance_c"]), pc(new["fee_credit_c"]), pc(old["fee_credit_c"]))
        tk = {} if toll_rule is None else {"FC": pc(body["fee_c"]), "toll_rule": toll_rule}
        if not _adds_up(ctx, body, proofs, out_C + ([tk["FC"]] if tk else []), nb, nf, of,
                        pre[2] if pre else None):
            return "does not add up"
        args = (prof, out_C, band if banded else None, nb, nf, of, body["fee"], opening)
        if _holds(ctx + b"compact", _points(*args, **tk), proofs, "rp", verify):
            return None
        if (free_fc or cap_each or zero_out) and \
                _holds(ctx + b"compact-alt", _points(*args, free_fc, cap_each, zero_out, **tk), proofs, "alt"):
            return None
        return "not shown to be in range (outputs, cap or band, new balance, fee credit)"
    op = proofs.get("out")
    if not isinstance(op, list) or len(op) != len(outs):
        return "output proofs missing"
    for i, C in enumerate(out_C):
        if not _rv(ctx + b"out" + bytes([i]), C - zk.G, {"p": op[i]}, "p", prof.out_bits, so(b"out" + bytes([i]))):
            o0 = proofs.get("out0")
            if not zero_out or not isinstance(o0, list) or len(o0) != len(outs) or \
                    not _rv(ctx + b"out0" + bytes([i]), C, {"p": o0[i]}, "p", prof.out_bits):
                return f"output {i} not shown to be in range"
    tot = zk.G * zk.ZERO
    for C in out_C:
        tot = tot + C
    if banded:
        top, bb = band[1], band_bits(*band)
        if not _rv(ctx + b"band_lo", tot - zk.G * zk.sc(band[0]), proofs, "band_lo", bb, so(b"band_lo")):
            return "below its stated band"
        upper_ok = _rv(ctx + b"band_hi", zk.G * zk.sc(top) - tot, proofs, "band_hi", bb, so(b"band_hi"))
    else:
        top = prof.cap
        upper_ok = _rv(ctx + b"cap", zk.G * zk.sc(top) - tot, proofs, "cap", 63, so(b"cap"))
    if not upper_ok:
        ce = proofs.get("cap_each")
        if not cap_each or not isinstance(ce, list) or len(ce) != len(outs) or not all(
                _rv(ctx + b"cap_each" + bytes([i]), zk.G * zk.sc(top) - C, {"p": ce[i]}, "p", 63)
                for i, C in enumerate(out_C)):
            return "over its stated band" if banded else "over the per-payment cap"
    nb, nf = pc(new["balance_c"]), pc(new["fee_credit_c"])
    B = prof.bal_bits
    FC = pc(body["fee_c"]) if toll_rule is not None else zk.G * zk.sc(body["fee"])
    if toll_rule is not None:
        floor, num, den, tb = toll_rule
        if not _rv(ctx + b"toll", (FC - zk.G * zk.sc(floor)) * zk.sc(den) - tot * zk.sc(num), proofs, "toll", tb,
                   so(b"toll")):
            return "the toll is not shown to follow the schedule for the hidden amount"
        if opening and not _rv(ctx + b"toll_fee", FC, proofs, "toll_fee", B, so(b"toll_fee")):
            return "the toll is not shown to be in range"
    if not _rv(ctx + b"bal", nb, proofs, "bal", B, so(b"bal")):
        return "new balance not shown to be zero or above"
    F = fc_w(prof)
    if not _rv(ctx + b"fc", nf, proofs, "fc", F, so(b"fc")):
        return "new fee credit not shown to be zero or above"
    of = pc(old["fee_credit_c"])
    if opening:
        if not _rv(ctx + b"open", nf - zk.G * zk.sc(prof.open_fee), proofs, "open", F, so(b"open")):
            return "opening fee not paid"
    else:
        if not _rv(ctx + b"fc_drop", of - nf, proofs, "fc_drop", F, so(b"fc_drop")):
            return "the fee credit grows only at opening"
        if not free_fc and not _rv(ctx + b"fc_use", FC - (of - nf), proofs, "fc_use", F,
                                    so(b"fc_use")):
            return "prepaid fee credit turned into spendable balance"
    extra_out = [FC] if toll_rule is not None else []
    return None if _adds_up(ctx, body, proofs, out_C + extra_out, nb, nf, of) else "does not add up"

def _pcs_compact(body):

    try:
        fs = [o["c"] for o in body["outputs"]] + [body["new_head"]["balance_c"], body["new_head"]["fee_credit_c"],
             body["old_head"]["fee_credit_c"], body["old_head"]["balance_c"]] + \
            [d["c"] for d in body["folds"] if "c" in d]
        if any(type(f) is not str or len(f) != 2 * zk.PT for f in fs):
            return None
        P = zk.pts_fast([bytes.fromhex(f) for f in fs])
    except ValueError:
        return None
    if P is None:
        return None
    k = len(body["outputs"])
    return P[:k], tuple(P[k:k + 3]), P[k + 3:]

def _adds_up(ctx, body, proofs, out_C, nb, nf, of, pre=None) -> bool:
    if pre is not None:
        ins, credits = [pre[0], of], iter(pre[1:])
        for d in body["folds"]:
            ins.append(next(credits) if "c" in d else zk.G * zk.sc(d["amount"]))
        bp = proofs.get("balance")
        return type(bp) is str and zk.balance_verify(ctx, ins, out_C + [nb, nf], body["fee"], bytes.fromhex(bp))
    ins = [pc(body["old_head"]["balance_c"]), of]
    for d in body["folds"]:
        ins.append(pc(d["c"]) if "c" in d else zk.G * zk.sc(d["amount"]))
    bp = proofs.get("balance")
    return type(bp) is str and zk.balance_verify(ctx, ins, out_C + [nb, nf], body["fee"], bytes.fromhex(bp))

def shrink_ok(body: dict, proofs: dict, compact: bool = False, bal_bits: int = 63) -> bool:

    try:
        B = with_bits(PROFILES["coin"], bal_bits).bal_bits
        C = pc(body["old_head"]["balance_c"]) - pc(body["new_head"]["balance_c"]) - zk.G
        if compact:
            return _holds(body_digest(body) + b"shrink", [(C, B)], proofs, "shrink")
        return _rv(body_digest(body) + b"shrink", C, proofs, "shrink", B)
    except (zk.ZkError, KeyError, TypeError, ValueError, AttributeError):
        return False

def proof_size(proofs: dict) -> int:
    n = 0
    for v in proofs.values():
        n += sum(len(x) // 2 for x in v) if isinstance(v, list) else len(v) // 2
    return n
