import math
import os
import random
import threading
import time

from . import core
from . import guyfawkes as gf

LAB_SECRET = os.urandom(32)

UPPER_BAND_LO = 100_000_000

def gf_applies(roster, P, cert) -> bool:

    return core.stage1_applies(P, cert.body, roster)

class GFNet:

    def __init__(self, lab, D_off=0.200, B=0.020, chain_len=16384, slot=0.020, delay_median=0.040, delay_spread=0.25, seed=1):
        self.lab, self.D_off, self.B = lab, D_off, B
        lab.gf = self
        self.rnd = random.Random(seed)
        self.delay_median, self.delay_spread = delay_median, delay_spread
        self.now = 0.0
        self.t0, self.slot, self.chain_len, self.seed = 0.0, slot, chain_len, seed
        self.wall0 = None
        self.lock = threading.Lock()
        self.signers = {}
        self.held = {}
        self.views = {c.seat: gf.TimedVerifier(c.seat, B) for c in lab.checkers}
        self.behavior = {}
        self.commit_delay_extra = {}
        self.log = []
        self.confirmed = {}

        lab.P.stage1_floor = UPPER_BAND_LO
        self.sent_at = {}
        self.arrived = set()
        for c in lab.checkers:
            self.install(c)
        self.wire_legs = {}

    def install(self, c, fresh=False):

        key = c.vk.hex()
        with self.lock:
            self.held.setdefault(c.seat, []).append(key)
            if fresh and self.by_key():
                v = gf.TimedVerifier(c.seat, self.B)
                for s in self.signers.values():
                    v.register(s.sid, s.anchor, s.n, self.t0, self.slot)
                self.views[c.seat] = v
        c.gf_commit = lambda seat, msg: self.commit_at_sign(seat, msg, key)
        c.gf_check = self.check_at_accept
        c.gf_wire = self.check_wire
        self.lab.roster.gf_vote = self.vote_wire

    def by_key(self):
        return self.lab.P.fixes["gf_chain_by_key"]

    def chain_id(self, seat, key=None):

        return f"{seat}:{key or self.held[seat][-1]}" if self.by_key() else seat

    def key_at(self, seat, epoch):

        r = self.lab.roster
        k = r.epochs[epoch].get(seat)
        if k is not None and getattr(r, "key_rotation", False):
            k = r.key_chain(seat, k)[-1]
        return k

    def commit_at_sign(self, seat, msg, key=None):

        if self.behavior.get(seat) == "no_commit":
            return None
        t = self.clock()
        i = self.slot_for(t)
        if i > self.chain_len:
            return None
        r = os.urandom(32)
        c = self.signer(seat, key).commit_at(i, gf.sealed(msg, r)).hex()
        self.sent_at[(seat, c)] = t
        if self.behavior.get(seat) == "wild_step":
            i = 10 ** 12
        return {"i": i, "c": c, "r": r.hex()}

    def signer(self, seat, key=None):

        cid = self.chain_id(seat, key)
        with self.lock:
            s = self.signers.get(cid)
            if s is None:
                h = self.held.get(seat, [])
                nth = h.index(key) if key in h else len(h) - 1
                seed = core.H("gf-seed", LAB_SECRET, seat, nth if self.by_key() else 0) \
                    if self.lab.P.fixes["gf_secret_chains"] else core.H("gf-seed", seat, self.seed)
                s = gf.Signer(cid, n=self.chain_len, seed=seed)
                for v in self.views.values():
                    v.register(cid, s.anchor, s.n, self.t0, self.slot)
                self.signers[cid] = s
            return s

    def clock(self):

        w = self.wall0
        return self.now + (time.perf_counter() - w if w is not None else 0.0)

    def reveal_time(self, i):
        return self.t0 + i * self.slot

    def slot_for(self, t):

        return max(1, math.ceil((t + self.D_off - self.t0) / self.slot - 1e-9))

    def delay(self):
        return self.delay_median * self.rnd.lognormvariate(0.0, self.delay_spread)

    def set_clock(self, seat, offset_s=0.0, trusted=True):
        self.views[seat].offset, self.views[seat].trusted = offset_s, trusted

    def deliver(self, msgs: dict, gfcs: dict, verifiers, t_start, epoch):

        steps = {}
        for seat, m in msgs.items():
            g = gfcs.get(seat)
            if not core.gfc_ok({"gfc": g}):
                continue
            i, c = g["i"], bytes.fromhex(g["c"])
            if not 1 <= i <= self.chain_len:
                continue
            D = self.reveal_time(i)
            steps[seat] = (i, D, bytes.fromhex(g["r"]))
            cid = self.signer(seat, self.key_at(seat, epoch)).sid
            t = self.sent_at.get((seat, g["c"]), t_start)
            for v in verifiers:
                self.arrived.add((v, seat, g["c"]))
                extra = self.commit_delay_extra.get((seat, v), 0.0)
                if extra == float("inf"):
                    continue
                self.views[v].receive_commit(cid, i, c, D, t + self.delay() + extra)
        return steps

    def reveal_round(self, msgs: dict, steps: dict, verifiers, t_request, epoch):

        passed, decided = {}, t_request
        for v in verifiers:
            ok = set()
            for seat, (i, D, r) in steps.items():
                good, t = self.judge(v, seat, i, D, r, msgs[seat], t_request, epoch)
                decided = max(decided, t)
                if good:
                    ok.add(seat)
            passed[v] = ok
        return passed, decided

    def judge(self, v, seat, i, D, r, msg, t_request, epoch):

        chain = self.signer(seat, self.key_at(seat, epoch))
        x = chain.reveal(i)
        if self.behavior.get(seat) == "bad_reveal":
            x = core.H("not the key", x)
        t = max(D + self.delay(), t_request)

        view = self.views[v]
        if view.local(t) < D:
            t = D - view.offset
        return view.check(chain.sid, i, x, gf.sealed(msg, r), t), t

    def leg_epoch(self, cert):

        P, r = self.lab.P, self.lab.roster
        try:
            ke = core.key_epoch(P, r, cert.body)
        except core.Refused:
            return None
        if getattr(r, "key_rotation", False) and not r.key_live(ke, r.current(), P.epoch_grace):
            return None
        return ke

    def check_at_accept(self, v, cert):

        bd = cert.digest()
        ke = self.leg_epoch(cert)
        if ke is None:
            return set()
        ok = self.check_legs(v, {s: e.get("gfc") for s, e in cert.sigs.items() if isinstance(e, dict)},
                             lambda seat: core.gf_msg(bd, seat), ke)
        if len(ok & set(core.valid_signers(self.lab.P, self.lab.roster, cert))) >= self.lab.P.n:
            with self.lock:
                self.confirmed.setdefault(bd, set()).add(v)
        return ok

    def sign_wire_leg(self, seat, m):

        c = self.commit_at_sign(seat, m)
        if c is not None:
            self.wire_legs.setdefault(m, {})[seat] = c

    def check_wire(self, v, w):

        m = core.wire_msg(w)
        e = w.get("epoch") if isinstance(w, dict) else None
        if getattr(self.lab.P, "wire_gf_all", False) and not (isinstance(e, int) and 0 <= e < len(self.lab.roster.epochs)
                                                               and v in self.lab.roster.epochs[e]):
            return set()
        return self.check_legs(v, self.wire_legs.get(m, {}), lambda seat: m, w["epoch"])

    def vote_wire(self, v, w):

        c = self.lab.net.checkers.get(v) if isinstance(self.lab.net.checkers, dict) else None
        if c is not None and c.behavior == "rotten":
            return set(self.lab.roster.epochs[w["epoch"]]) if isinstance(w.get("epoch"), int) else set()
        return self.check_wire(v, w)

    def check_legs(self, v, legs, msg_of, epoch):
        ok = set()
        for seat, g in legs.items():
            if seat not in self.views or self.key_at(seat, epoch) is None or not core.gfc_ok({"gfc": g}) or not 1 <= g["i"] <= self.chain_len:
                continue
            if (v, seat, g["c"]) not in self.arrived and (seat, g["c"]) in self.sent_at:
                self.deliver({seat: None}, {seat: g}, [v], None, epoch)
            if self.judge(v, seat, g["i"], self.reveal_time(g["i"]), bytes.fromhex(g["r"]), msg_of(seat),
                          self.clock(), epoch)[0]:
                ok.add(seat)
        return ok

def pay(lab, g: GFNet, w, outputs, folds=(), gap=None, hold=None, **kw):

    P = w.P
    kw.setdefault("epoch", w.roster.current())
    folds = [w.claimed(f) for f in folds]
    binding = w.bind(outputs, folds, **kw)
    folds = [w.approvals(f, binding) for f in folds]
    req = w.build(outputs, folds, **kw)
    t_wall = g.wall0 = time.perf_counter()
    try:
        cert = w.collect(req)
        round_s = time.perf_counter() - t_wall
    except BaseException:
        g.wall0 = None
        raise
    w.advance(cert)
    if hold is not None:
        g.now, g.wall0 = g.clock(), None
        hold()
        g.wall0 = time.perf_counter()
    report = {"applies": gf_applies(w.roster, P, cert), "round_s": round_s}
    if not report["applies"]:
        g.now, g.wall0 = g.clock(), None
        try:
            w.acceptance(cert)
        except (core.Refused, core.Silent) as e:
            w.accept_error = getattr(e, "why", str(e))
        return cert, report
    head = cert.spent_head()
    epoch = g.leg_epoch(cert)
    if epoch is None:
        epoch = core.check_epoch(P, w.roster, head)
    vps = core.verifier_places(P, w.roster, head)
    ed_ok = set(core.valid_signers(P, w.roster, cert))
    bd = cert.digest()
    msgs = {s: core.gf_msg(bd, s) for s in ed_ok}
    t_sign = g.now
    steps = g.deliver(msgs, {s: cert.sigs[s].get("gfc") for s in ed_ok}, vps, t_sign, epoch)
    report["signers"] = len(cert.sigs)
    t_request = t_sign + (round_s + g.delay() + g.delay() if gap is None else gap)
    passed, decided = g.reveal_round(msgs, steps, vps, t_request, epoch)
    both = {v: passed[v] & ed_ok for v in vps}
    confirm = [v for v in vps if len(both[v]) >= P.n]
    first, report["spares_used"] = decided, 0
    while len(confirm) < P.u:

        want = P.n - sorted((len(both[v]) for v in vps), reverse=True)[P.u - 1]
        spares = w.use_spares(cert, want)
        if not spares:
            break
        report["spares_used"] += len(spares)
        ed_ok |= set(spares)
        msgs.update({s: core.gf_msg(bd, s) for s in spares})
        t_again = max([decided] + [t_sign + round_s + at for at in spares.values()]) + g.delay() + g.delay()
        for s in spares:
            st = g.deliver({s: msgs[s]}, {s: cert.sigs[s].get("gfc")}, vps, t_sign, epoch)
            more, t = g.reveal_round(msgs, st, vps, t_again, epoch)
            decided = max(decided, t)
            for v in vps:
                passed[v] |= more[v]
        both = {v: passed[v] & ed_ok for v in vps}
        confirm = [v for v in vps if len(both[v]) >= P.n]
    g.now, g.wall0 = decided, None
    report["signers"] = len(cert.sigs)
    report["spare_wait_s"] = decided - first
    report.update(gap_s=t_request - t_sign, wait_s=max(0.0, decided - t_request), confirmed=len(confirm),
                  both_min=min(len(both[v]) for v in vps))
    g.confirmed[bd] = set(confirm)
    try:
        w.acceptance(cert, avoid=[v for v in vps if v not in confirm])
        report["accepted"] = True
    except (core.Refused, core.Silent) as e:
        w.accept_error = getattr(e, "why", str(e))
        cert.accept = None
        report["accepted"] = False
        report["why"] = w.accept_error
    g.log.append(("pay", report))
    return cert, report

def wire(lab, g: GFNet, payee, amount, gap=0.0, tamper_ed=None, **kw):

    P, roster = lab.P, lab.roster
    fold = lab.wire(payee, amount, **kw)
    w = fold["wire"]
    if tamper_ed:
        for s in tamper_ed:
            if s in fold["quorum"]:
                fold["quorum"][s] = "00" * 64
    vps = core.wire_verifier_places(P, roster, w)
    m = core.wire_msg(w)
    e = w["epoch"]
    ed_ok = set()
    for s, sig in fold["quorum"].items():
        vk = roster.key(e, s)
        try:
            vk.verify(m, bytes.fromhex(sig))
            ed_ok.add(s)
        except Exception:
            pass
    msgs = {s: m for s in fold["quorum"]}
    t_sign = g.now
    steps = g.deliver(msgs, g.wire_legs.get(m, {}), vps, t_sign, e)
    passed, decided = g.reveal_round(msgs, steps, vps, t_sign + gap, e)
    g.now = decided
    stake = roster.epoch_stake[e] if e < len(roster.epoch_stake) else {}
    total = sum(stake.get(s, 0) for s in roster.epochs[e])
    confirm = [v for v in vps if 3 * sum(stake.get(s, 0) for s in passed[v] & ed_ok) > 2 * total]
    core_why = core.consortium_check(roster, w, fold["quorum"])
    report = {"core": core_why, "confirmed": len(confirm), "wait_s": max(0.0, decided - (t_sign + gap))}
    ok = core_why is None and len(confirm) >= P.u
    report["admitted"] = ok
    g.confirmed[m] = set(confirm)
    g.log.append(("wire", report))
    return (fold if ok else None), report

def acceptance_ok(P, roster, g: GFNet, cert) -> str | None:

    why = core.acceptance_ok(P, roster, cert)
    if why or not gf_applies(roster, P, cert):
        return why
    acc = cert.accept if isinstance(cert.accept, dict) else {}
    both = len(set(acc) & g.confirmed.get(cert.digest(), set()))
    if both < P.u:
        return f"only {both} acceptances with a Guy Fawkes confirmation of the {P.u} needed"
    return None
