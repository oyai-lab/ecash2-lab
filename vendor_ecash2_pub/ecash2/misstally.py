from . import bls
from .core import H, Refused, Silent, check_epoch, node_key, signer_places, verifier_places
from .miss import SILENT_KINDS, answers

def juries(P, roster, head: dict) -> list:

    return [(list(signer_places(P, roster, head))[:P.m], P.n), (list(verifier_places(P, roster, head)), P.u)]

def jury_of(P, roster, head: dict, x: str):

    for places, t in juries(P, roster, head):
        if x in places:
            return places, t
    return None

def slot(head: dict) -> tuple:
    return (head["account"], head["index"], head.get("round"), head["epoch"])

def statement_msg(head: dict, x: str) -> bytes:
    return H("misstally", head["account"], head["index"], head.get("round"), head["epoch"], x)

def consensus_of(P, roster, e: int, x: str) -> int:

    k = node_key(roster, e, x) if getattr(P, "distinct_nodes", False) else x
    h = int.from_bytes(H("nodeconsensus", k)[:8], "big") % P.tally_consensuses
    if getattr(P, "node_cons_by_tier", False):

        tp = getattr(roster, "tier_pools", None)
        t = tp.seat_tier(roster, e, x) if tp is not None else None
        if t is None:
            return -1
        return [lv.name for lv in tp.levels].index(t) * P.tally_consensuses + h
    return h

def sign(checker, head: dict, x: str) -> bytes:

    P, r = checker.P, checker.roster
    if checker.behavior in SILENT_KINDS:
        raise Silent(checker.seat)
    e = check_epoch(P, r, head)
    if checker.behavior != "rotten":
        j = jury_of(P, r, head, x)
        if j is None or checker.seat not in j[0] or checker.seat == x:
            raise Refused("miss tally: not jurymates on this payment")
        if answers(checker.net, x):
            raise Refused("miss tally: the seat answers")
    return bls.sign(checker.bsk_for(e), statement_msg(head, x))

def statements(lab, head: dict, accused=None) -> list:

    P, r, net = lab.P, lab.roster, lab.net
    out = []
    for places, _t in juries(P, r, head):
        xs = [s for s in places if not answers(net, s)] if accused is None else [s for s in accused if s in places]
        for x in sorted(set(xs)):
            for j in places:
                if j == x:
                    continue
                c = net.checkers.get(j)
                if c is None:
                    continue
                try:
                    out.append((slot(head), x, j, sign(c, head, x)))
                except (Refused, Silent):
                    continue
    return sorted(out, key=lambda s: (s[0], s[1], s[2]))

def proof_ok(P, roster, ev: dict, head: dict) -> "str | None":

    try:
        if tuple(ev["slot"]) != slot(head):
            return "miss tally: not this payment"
        x, signers = ev["accused"], ev["signers"]
        j = jury_of(P, roster, head, x)
        if j is None:
            return "miss tally: the accused sat on no jury of this payment"
        places, t = j
        if not isinstance(signers, list) or signers != sorted(set(signers)) or x in signers or \
                not set(signers) <= set(places):
            return "miss tally: signers repeated, the accused, or off its jury"
        if len(signers) < t:
            return f"miss tally: {len(signers)} statements, {t} needed"
        e = check_epoch(P, roster, head)
        pks = [roster.bls_key(e, s) for s in signers]
        if any(k is None for k in pks):
            return "miss tally: a signer has no key"
        if not bls.fast_aggregate_verify(pks, statement_msg(head, x), bytes.fromhex(ev["sig"])):
            return "miss tally: the folded signature fails"
    except (KeyError, TypeError, ValueError, Refused) as z:
        return f"miss tally: {getattr(z, 'why', z)}"
    return None

def _order(st) -> tuple:

    return (repr(st[0]), st[1], st[2])

def juror_lists(stmts) -> dict:

    out: dict = {}
    for st in stmts:
        out.setdefault(st[2], []).append(st)
    return {j: sorted(v, key=_order) for j, v in out.items()}

def merged(lists: dict):

    import heapq
    good = []
    for j in sorted(lists):
        v = lists[j]
        if all(_order(a) <= _order(b) for a, b in zip(v, v[1:])) and all(st[2] == j for st in v):
            good.append(v)
    return heapq.merge(*good, key=_order)

class Tally:

    def __init__(self, cid: int):
        self.cid = cid
        self.pending: dict = {}
        self.heads: dict = {}
        self.proven: dict = {}
        self.refused: list = []
        self.closed: dict = {}
        self.false: dict = {}
        self.struck: list = []

    def take(self, P, roster, head: dict, stmts) -> int:

        n = 0
        s0 = slot(head)
        self.heads[s0] = head
        jury: dict = {}
        for s, x, j, sig in stmts:
            if s != s0 or consensus_of(P, roster, head["epoch"], x) != self.cid:
                self.refused.append("miss tally: another payment or another node consensus")
                continue
            if x not in jury:
                jury[x] = jury_of(P, roster, head, x)
            if jury[x] is None or j == x or j not in jury[x][0]:

                self.refused.append("miss tally: the juror or the accused is not on this payment's jury")
                continue
            row = self.pending.setdefault((s, x), {})
            if j not in row:
                row[j] = sig
                n += 1
        return n

    def take_grouped(self, P, roster, heads: dict, stream) -> int:

        n, last, s0, jury = 0, None, None, {}
        for st in stream:
            s, x, j, sig = st
            if last is not None and _order(st) < last:
                self.refused.append("miss tally: out of the merge's order")
                continue
            last = _order(st)
            head = heads.get(s)
            if head is None or consensus_of(P, roster, head["epoch"], x) != self.cid:
                self.refused.append("miss tally: another payment or another node consensus")
                continue
            if s != s0:
                s0, jury = s, {}
                self.heads[s] = head
            if x not in jury:
                jury[x] = jury_of(P, roster, head, x)
            if jury[x] is None or j == x or j not in jury[x][0]:
                self.refused.append("miss tally: the juror or the accused is not on this payment's jury")
                continue
            row = self.pending.setdefault((s, x), {})
            if j not in row:
                row[j] = sig
                n += 1
        return n

    def close(self, P, roster, e: int) -> dict:

        out = self.proven.setdefault(e, {})
        for (s, x), row in sorted(self.pending.items()):
            if s[3] != e:
                continue
            head = self.heads[s]
            j = jury_of(P, roster, head, x)
            if j is None:
                self.refused.append("miss tally: the accused sat on no jury")
                continue
            places, t = j
            pks, good = [], []
            for juror in sorted(row):
                if juror == x or juror not in places:
                    continue
                pk = roster.bls_key(e, juror)
                if pk is not None and bls.verify(pk, statement_msg(head, x), row[juror]):
                    good.append(juror)
            if len(good) < t:
                continue
            ev = {"slot": list(s), "accused": x, "signers": good,
                  "sig": bls.aggregate([row[g] for g in good]).hex()}
            unit = node_key(roster, e, x) if getattr(P, "distinct_nodes", False) else x
            out.setdefault(unit, []).append(ev)
        for k in [k for k in self.pending if k[0][3] == e]:
            self.closed[k] = self.pending.pop(k)
        return out

    def refute(self, P, roster, cert) -> list:

        from .core import valid_approvers, valid_signers
        head = cert.body["old_head"]
        s0 = slot(head)
        good = set(valid_signers(P, roster, cert, signer_places(P, roster, head)))
        if getattr(P, "tally_checker_refute", False):
            good |= set(valid_approvers(P, roster, cert))
        nodes = getattr(P, "distinct_nodes", False)
        out = []
        for x in sorted(good):
            for store in (self.pending, self.closed):
                row = store.get((s0, x))
                if not row:
                    continue
                for j in sorted(row):
                    u = node_key(roster, head["epoch"], j) if nodes else j
                    f = self.false.setdefault(head["epoch"], {})
                    f[u] = f.get(u, 0) + 1
                    out.append((j, x))
                store.pop((s0, x))
        if getattr(P, "tally_strike", False) and good:
            for e, units in self.proven.items():
                for unit in list(units):
                    keep = []
                    for ev in units[unit]:
                        if tuple(ev["slot"]) == s0 and ev["accused"] in good:
                            self.struck.append(ev)
                        else:
                            keep.append(ev)
                    if keep:
                        units[unit] = keep
                    else:
                        del units[unit]
        return out

class TallyBook:

    def __init__(self, P, roster=None):
        n = P.tally_consensuses
        tp = getattr(roster, "tier_pools", None) if roster is not None else None
        if getattr(P, "node_cons_by_tier", False) and tp is not None:
            n *= len(tp.levels)
        self.tallies = [Tally(i) for i in range(n)]

    def _t(self, c: int) -> "Tally":
        while c >= len(self.tallies):
            self.tallies.append(Tally(len(self.tallies)))
        return self.tallies[c]

    def send(self, P, roster, head: dict, stmts) -> int:

        by: dict = {}
        for st in stmts:
            by.setdefault(consensus_of(P, roster, head["epoch"], st[1]), []).append(st)
        return sum(self._t(c).take(P, roster, head, v) for c, v in sorted(by.items()) if c >= 0)

    def send_merged(self, P, roster, heads: list, lists: dict) -> int:

        hs = {slot(h): h for h in heads}
        parts: dict = {}
        for st in merged(lists):
            h = hs.get(st[0])
            if h is None:
                continue
            parts.setdefault(consensus_of(P, roster, h["epoch"], st[1]), []).append(st)
        return sum(self._t(c).take_grouped(P, roster, hs, v) for c, v in sorted(parts.items()) if c >= 0)

    def close(self, P, roster, e: int) -> dict:
        out: dict = {}
        for t in self.tallies:
            for unit, evs in t.close(P, roster, e).items():
                out.setdefault(unit, []).extend(evs)
        return out

    def proven(self, e: int) -> dict:
        out: dict = {}
        for t in self.tallies:
            for unit, evs in t.proven.get(e, {}).items():
                out.setdefault(unit, []).extend(evs)
        return out

    def refute(self, P, roster, cert) -> list:

        return [p for t in self.tallies for p in t.refute(P, roster, cert)]

    def heads(self) -> dict:
        out: dict = {}
        for t in self.tallies:
            out.update(t.heads)
        return out

def accused(book, e: int) -> list:

    out = {}
    for t in book.tallies:
        for store in (t.pending, t.closed):
            for (s, x) in store:
                if s[3] == e and s in t.heads:
                    out[(s, x)] = t.heads[s]
        for evs in t.proven.get(e, {}).values():
            for ev in evs:
                s = tuple(ev["slot"])
                if s in t.heads:
                    out[(s, ev["accused"])] = t.heads[s]
    return [(s, x, out[(s, x)]) for (s, x) in sorted(out, key=repr)]

def answer(lab, head: dict, x: str):

    from .core import Certificate, deser, valid_approvers, valid_signers
    P, R, net = lab.P, lab.roster, lab.net
    me = net.checkers.get(x)
    if me is None or me.behavior == "silent":
        return None
    key = H("vhead", head["account"], head["index"])
    sp, cp = signer_places(P, R, head), verifier_places(P, R, head)
    if x in sp:
        for j in cp:
            c = net.checkers.get(j)
            if c is None or c.behavior == "silent":
                continue
            row = c.mem.lookup(key)
            if not row or not row[3]:
                continue
            try:
                cert = deser(row[3])
            except Exception:
                continue
            if x in valid_signers(P, R, cert, sp):
                return cert
    if x in cp and getattr(P, "tally_checker_refute", False):
        sig = me.__dict__.get("approved", {}).get(key)
        row = me.mem.lookup(key)
        if sig is not None and row and row[3]:
            try:
                k = deser(row[3])
            except Exception:
                return None
            cert = Certificate(k.body, k.sigs, k.skips, None, None, {x: sig}, k.owner, k.releases)
            if x in valid_approvers(P, R, cert):
                return cert
    return None

def answer_all(lab, book, e: int) -> list:

    out, seen = [], set()
    for s, x, head in accused(book, e):
        if (s, x) in seen:
            continue
        seen.add((s, x))
        cert = answer(lab, head, x)
        if cert is not None:
            out += book.refute(lab.P, lab.roster, cert)
    return out

def penalized(P, roster, e: int) -> set:

    book = getattr(roster, "tally_book", None)
    if book is None:
        return set()
    out = {u for u, evs in book.proven(e).items() if len(evs) >= P.tally_min}
    if not getattr(P, "tally_false_penalty", True):
        return out
    for t in book.tallies:
        out |= {u for u, k in t.false.get(e, {}).items() if k >= P.tally_min}
    return out

def removals(P, roster, e: int) -> list:

    out = penalized(P, roster, e)
    seats = roster.epochs[e]
    if getattr(P, "distinct_nodes", False):
        return sorted(s for s in seats if node_key(roster, e, s) in out)
    return sorted(s for s in seats if s in out)

def toll_shares(P, roster, e: int, total: int, seats=None) -> dict:

    seats = roster.epochs[e] if seats is None else seats
    nodes = getattr(P, "distinct_nodes", False)
    units = sorted({(node_key(roster, e, s) if nodes else s) for s in seats} - {None})
    good = [u for u in units if u not in penalized(P, roster, e)]
    if not good:
        return {}
    q = total // len(good)
    return {u: q for u in good}

def policy(P, roster, e: int) -> tuple:

    pen = penalized(P, roster, e)
    nodes = getattr(P, "distinct_nodes", False)
    paused = roster.__dict__.setdefault("paused", {})
    expelled = roster.__dict__.setdefault("expelled", set())
    returned = roster.__dict__.setdefault("returned", {})
    nxt = e + 1
    keys = dict(roster.epochs[-1])
    acted = set()
    for s, k in sorted(roster.epochs[e].items()):
        u = node_key(roster, e, s) if nodes else s
        if u not in pen or s in expelled:
            continue
        acted.add(s)
        have = roster.stake.get(s, 0)
        with roster.burn_lock:
            if P.silence_policy == "expel":
                back = int(have * P.stake_return)
                roster.stake[s] = 0
                roster.burned += have - back
                returned[s] = returned.get(s, 0) + back
                expelled.add(s)
                paused.pop(s, None)
            else:
                amt = int(have * P.pause_burn)
                roster.stake[s] = have - amt
                roster.burned += amt
                paused[s] = (k, nxt + P.pause_epochs)
    for s, (k, back_at) in list(paused.items()):
        if s in expelled:
            continue
        if nxt >= back_at:
            keys[s] = k
            paused.pop(s)
        else:
            keys.pop(s, None)
    for s in expelled:
        keys.pop(s, None)
    return acted, keys

def paused_units(P, roster, e: int) -> set:

    return {s for s, (_, back_at) in roster.__dict__.get("paused", {}).items() if e < back_at}
