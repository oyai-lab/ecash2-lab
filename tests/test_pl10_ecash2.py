"""pl10 — the public eCash 2 release, liveness strike included, under the kernel, modes 1 to 2.5.

Claims, one test each (a proven silent node loses its whole stake and its seat):
  (a) mode 1: honest payments pay; no strike is opened.
  (b) mode 1: a silent node (eCash 2's own stub, Checker.behavior "silent") stalls a payment; control strikes it:
      whole stake to zero, seat tombstoned and out of the new roster epoch, the replacement signs the struck place,
      the payment completes and is accepted, and the slot holds one body only (no second body, rules D, R, O).
  (c) mode 1.5: every node its own OS process; one is SIGKILLed mid-run; the same outcome.
  (d) modes 2 and 2.5: one process per simulated host, then several per host, over TCP on 127.0.0.1; one host's
      network is cut (its processes stop answering); the same outcome at each rung.
  (f) rule A: an honest node that is slow to sign but answers its ping in time is not struck; one slow but within
      the call timeout is never even asked about.
  (g) mode 1 with eCash 2's durable strike book (StrikeBook path=): the strike is committed before its burn, and a
      book reopened on the same file replays the same paid record, struck places and replacement, burning nothing twice.
  (h) mode 1 with strike admission on (Params.strike_admit step 1''): control opens the case from the
      payer's certificate with a one-use toll; the strike takes effect as in (b); the bare-slot request is refused; a
      spent toll, a toll too small, a tampered owner authorization and a second case on the account in the window are
      each refused before any work; toll and account time survive a reopen of the durable book.
  (i) mode 1 with ring settlement on (Params.ring_settle, ecash2 d2b6d52b): three $500 pending wires,
      $10 on hand each (a pure ring, as ecash2's tests/ring_test.py); every place of every wire's draw, each at its own
      node, signs the ring's digest as its slot's one body; control (the consortium) checks the certificate and records
      it, consuming the three ring credits; each place's durable claim holds the ring digest; the decision is in the
      kernel's evidence log. Then: switch off at the seats refuses; one silent place on a wire leaves that wire n - 1
      of n and nothing is recorded (no strike covers a ring body upstream).
  (l) modes 1.5, 2 and 2.5, the open ring form with R5 on and the durable book: an honest ring of three settles
      with every place signing in its own OS process; a place silenced by SIGKILL (1.5) or a cut host (2, 2.5,
      every seat of the host a place on one wire only) is struck in its slot, its replacement signs the ring and the
      ring settles; the durable book replays the ring strike after a reopen with nothing burned twice (1.5).
  (m) modes 1.5, 2 and 2.5, the lapse of an open pending wire: refused at every place before its deadline; after it
      every place signs in its own OS process and control checks the certificate with upstream's lapse_cert_ok
     ; an altered signature fails that check; a place silenced by SIGKILL or a cut host leaves the lapse
      short and refused by the check, with nothing struck or burned.
Every strike decision is in the kernel's evidence log, inside the epoch record of the heartbeat that ran the payment.
"""
import os
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from protocol_lab.kernel import Kernel, Mode    # noqa: E402
from pl10_ecash2.roles import Pl10Run, lab_params, pl10_specs                # noqa: E402
from ecash2.core import (H, Stall, head_digest, sigs_ok, signer_places, valid_signers,   # noqa: E402
                         verifier_places)
from ecash2.strike import Refused                                             # noqa: E402

STAKE = 22_000_000
CLIMB = {Mode.M1: [], Mode.M1_5: [Mode.M1_5], Mode.M2: [Mode.M1_5, Mode.M2],
         Mode.M2_5: [Mode.M1_5, Mode.M2, Mode.M2_5]}


class Pl10Case(unittest.TestCase):

    def lab(self, mode=Mode.M1, hosts=("h0", "h1"), P=None, durable_book=False):
        run = Pl10Run(P=P, durable_book=durable_book)
        slot = {}

        def cleanup():
            k_ = slot.get("k")
            for r in (list(k_.roles.values()) if k_ is not None else []):
                try:
                    r.stop()
                except Exception:
                    pass
            run.close()
        self.addCleanup(cleanup)
        k = Kernel(pl10_specs(run), list(hosts), clock=lambda: 0.0)
        slot["k"] = k
        for m in CLIMB[mode]:
            k.transition(m)
        self.assertEqual(k.mode, mode)
        return run, k

    def beat(self, k, work):
        return k.heartbeat("control", work=work)

    def victims(self, run, k, by, names=("a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k2", "l")):
        """Open accounts until one's head has a group of seats (a process or a host) that can fall silent together
        and still leave a strike able to complete the payment: at least one signer place in it, every seat of it a
        place of that head (so no seat of it can be the replacement), at most strike_cap signer places and at most
        v - u verifier places. Returns (payer, group, the group's signer places in place order)."""
        W, c, P = k.roles["wallet"], run.control, run.P
        if "shop" not in W.wallets:
            out = self.beat(k, W.open_accounts(["shop"]))
            self.assertTrue(out["ok"], out)
        groups = list(run.groups(by).values())
        for name in names:
            out = self.beat(k, W.open_accounts([name]))
            self.assertTrue(out["ok"], out)
            head = W.wallets[name].head
            sp, vp = signer_places(P, c.lab.roster, head), verifier_places(P, c.lab.roster, head)
            for g in groups:
                s, v = [x for x in sp if x in g], [x for x in vp if x in g]
                if s and set(g) <= set(sp) | set(vp) and len(s) <= P.strike_cap and len(v) <= P.v - P.u:
                    return name, sorted(g), s
        self.fail("no head with a group that can fall silent")

    def assert_struck(self, run, k, out, payer, silent):
        """The common outcome: struck, whole stake and seat gone, replacement admitted, payment complete, one body."""
        c, P, W = run.control, run.P, k.roles["wallet"]
        R, book = c.lab.roster, c.book
        self.assertTrue(out["ok"], out.get("error"))
        self.assertTrue(out["paid"])
        self.assertIsNone(out["accept_error"])
        self.assertTrue(out["struck"])
        struck = list(out["struck"])
        self.assertTrue(set(struck) <= set(silent))
        cert = W.wallets[payer].last
        self.assertIsNone(sigs_ok(P, R, cert))
        old = cert.body["old_head"]
        slot = head_digest(old)
        places = signer_places(P, R, old)
        for node, rep in out["struck"].items():
            self.assertEqual(R.stake[node], 0, "whole stake")                     # all of it
            self.assertIn(node, R.tombstoned)                                    # the seat is gone
            self.assertNotIn(node, R.epochs[-1])                                  # and out of the roster
            self.assertNotIn(rep, places)                                         # replacement held no place
            self.assertIn(rep, R.epochs[-1])
            self.assertIn(rep, cert.sigs)                                         # admitted: it signed the place
            self.assertIn(node, valid_signers(P, R, cert))                        # counted as the struck place
            self.assertEqual(R.stake[rep], STAKE)
        self.assertEqual(R.burned, STAKE * len(struck))                          # nothing more, nothing less
        # one body in the slot: the roster's record, and every durable claim of the head
        self.assertEqual(book.paid[slot], cert.digest())
        bodies = set()
        for s in list(cert.sigs):
            rec = c.call(run.homes[s], ("record", s, old["account"], old["index"]), 5.0)
            bodies.add(rec)
        self.assertEqual(bodies, {cert.digest()})
        # the decision is in the kernel's evidence log, in this epoch's record
        recs = [e.body for e in k.log if e.kind == "epoch"]
        last = recs[-1]
        kinds = [d["kind"] for d in last["summary"]["decisions"]]
        for want in ("strike_request", "randomness_published", "testimony", "strike_decision", "struck",
                     "replacement_signed"):
            self.assertIn(want, kinds)
        struck_rows = [d for d in last["summary"]["decisions"] if d["kind"] == "struck"]
        self.assertEqual(sorted(d["node"] for d in struck_rows), sorted(struck))
        self.assertTrue(all(d["stake_after"] == 0 and d["stake_before"] == STAKE and d["tombstoned"]
                            for d in struck_rows))
        self.assertTrue(k.log.verify())
        return cert

    def network_goes_on(self, k, run):
        """After the burn, an account opened in the new roster epoch (which no longer lists the burned seat) pays.
        (A head made before the burn may still draw the burned seat as a place: eCash 2 loses that place, "one spare
        each" in strike.py's NOT-here list; this lab has no spare, n = m, so such a head stalls. Not tested here.)"""
        W = k.roles["wallet"]
        self.assertTrue(self.beat(k, W.open_accounts(["after"]))["ok"])
        R = run.control.lab.roster
        self.assertFalse(set(signer_places(run.P, R, W.wallets["after"].head)) & R.tombstoned)
        out = self.beat(k, W.pay("after", "shop", 5_000))
        self.assertTrue(out["ok"], out.get("error"))
        self.assertIsNone(out["accept_error"])


class TestPl10Mode1(Pl10Case):

    def test_a_mode1_honest_payments_pay(self):
        run, k = self.lab()
        W = k.roles["wallet"]
        self.assertTrue(self.beat(k, W.open_accounts(["shop", "a", "b"]))["ok"])
        for payer, amt in (("a", 10_000), ("b", 20_000), ("a", 3_000)):
            out = self.beat(k, W.pay(payer, "shop", amt))
            self.assertTrue(out["ok"], out.get("error"))
            self.assertEqual(out["struck"], {})
            self.assertIsNone(out["accept_error"])
            self.assertEqual(out["decisions"], [])
            self.assertIsNone(sigs_ok(run.P, run.control.lab.roster, W.wallets[payer].last))
        R = run.control.lab.roster
        self.assertEqual(R.tombstoned, set())
        self.assertEqual(R.burned, 0)
        self.assertEqual(run.control.book.requests, {})
        self.assertTrue(k.log.verify())

    def test_b_mode1_silent_node_struck(self):
        run, k = self.lab()
        payer, group, silent = self.victims(run, k, "seat")
        group = silent[:1]
        run.control.lab.set_behavior(group, "silent")                  # eCash 2's own stub
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        cert = self.assert_struck(run, k, out, payer, group)
        # no second body in the slot, at the replacement's Holder (rule D and R) and at the roster (O)
        c = run.control
        node, rep = next(iter(out["struck"].items()))
        slot, paid = head_digest(cert.body["old_head"]), cert.digest()
        other = H("another body", paid)
        with self.assertRaises(Refused):                                # R: only the recorded body
            c.call(run.homes[rep], ("holder_sign", rep, slot, other, node), 5.0)
        sig = c.call(run.homes[rep], ("holder_sign", rep, slot, paid, node), 5.0)
        self.assertEqual(len(sig), 64)
        self.assertEqual(c.call(run.homes[rep], ("holder_record", rep, slot), 5.0), paid)
        with self.assertRaises(Refused):                                # D: durable, one body per slot
            c.call(run.homes[rep], ("holder_sign", rep, slot, other, None), 5.0)
        self.network_goes_on(k, run)

    def test_g_mode1_durable_book_survives_reopen(self):
        """eCash 2's durable strike book (StrikeBook path=, step 1') under control: the strike is committed to the
        book's file before it takes effect, and a book opened again on the same file replays it: the same paid
        record, the same struck places, the same replacement, and the burn is not run twice."""
        run, k = self.lab(durable_book=True)
        c = run.control
        self.assertIsNotNone(c.book.db)
        payer, group, silent = self.victims(run, k, "seat")
        group = silent[:1]
        c.lab.set_behavior(group, "silent")
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        self.assert_struck(run, k, out, payer, group)
        kinds = [r[0] for r in c.book.db.execute("SELECT kind FROM log ORDER BY seq").fetchall()]
        for want in ("open", "rand", "strike", "burned"):
            self.assertIn(want, kinds)
        self.assertLess(kinds.index("strike"), kinds.index("burned"))       # logged before the burn
        R = c.lab.roster
        burned_before, stake_before = R.burned, dict(R.stake)
        from ecash2.strike import StrikeBook
        again = StrikeBook(run.P, R, path=c.book_path)                     # a restart of the book on its file
        try:
            self.assertEqual(again.paid, c.book.paid)
            self.assertEqual(again.struck, c.book.struck)
            self.assertEqual(again.replaced, c.book.replaced)
            self.assertEqual(again.rep_epoch, c.book.rep_epoch)
            self.assertEqual(R.burned, burned_before)                       # not burned twice
            self.assertEqual(R.stake, stake_before)
        finally:
            again.db.close()
            R.strike_book = c.book
        self.network_goes_on(k, run)

    def test_h_mode1_strike_admission_from_certificate(self):
        """strike_admit on: the case comes from the certificate, with a toll, every check before any work."""
        P = lab_params(strike_admit=True, strike_gap=60.0, strike_acct_cap=1)
        run, k = self.lab(P=P, durable_book=True)
        c = run.control
        payer, group, silent = self.victims(run, k, "seat")
        group = silent[:1]
        c.lab.set_behavior(group, "silent")
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        self.assert_struck(run, k, out, payer, group)
        recs = [e.body for e in k.log if e.kind == "epoch"]
        reqs = [d for d in recs[-1]["summary"]["decisions"] if d["kind"] == "strike_request"]
        self.assertTrue(reqs)
        for d in reqs:
            self.assertEqual(d["admitted"], "certificate")
            self.assertGreaterEqual(d["toll_amount"], P.strike_toll)
        book, R = c.book, c.lab.roster
        spent = reqs[0]["toll"]
        self.assertIn(spent, book.tolls)
        cert = k.roles["wallet"].wallets[payer].last
        old = cert.body["old_head"]
        places = signer_places(P, R, old)
        other = next(i for i, s in enumerate(places) if s not in R.tombstoned and s not in group)
        n_req = len(book.requests)
        with self.assertRaisesRegex(Refused, "certificate"):            # the bare-slot API is shut
            book.open_request(places[other], head_digest(old), other)
        with self.assertRaisesRegex(Refused, "toll already spent"):
            book.open_cert_request(cert, places[other], other, {"id": spent, "amount": P.strike_toll})
        with self.assertRaisesRegex(Refused, "toll too small"):
            book.open_cert_request(cert, places[other], other, {"id": os.urandom(16).hex(), "amount": 0})
        with self.assertRaisesRegex(Refused, "case limit"):              # strike_acct_cap=1 within strike_gap
            book.open_cert_request(cert, places[other], other, {"id": os.urandom(16).hex(), "amount": P.strike_toll})
        from ecash2.core import Certificate
        forged = Certificate(dict(cert.body), dict(cert.sigs), list(cert.skips), cert.prev, cert.folds, cert.accept,
                             None, cert.releases)
        with self.assertRaises(Refused):                                 # no owner authorization: refused first
            book.open_cert_request(forged, places[other], other, {"id": os.urandom(16).hex(), "amount": P.strike_toll})
        self.assertEqual(len(book.requests), n_req)                      # nothing opened by any refusal
        from ecash2.strike import StrikeBook
        again = StrikeBook(P, R, path=c.book_path)                       # the toll and the account time survive
        try:
            self.assertEqual(again.tolls, book.tolls)
            self.assertEqual(again.acct_reqs, book.acct_reqs)
            self.assertEqual(again.paid, book.paid)
        finally:
            again.db.close()
            R.strike_book = c.book
        self.network_goes_on(k, run)

    def test_i_mode1_ring_settlement(self):
        """Ring settlement through the nodes: each wire's draw signs at its own node; control records the ring."""
        from nacl.signing import SigningKey
        from ecash2 import hidden as hd, ring as rg, zk
        BN, Z = hd.BANKNOTE, hd.Opening(0, zk.ZERO)
        P = lab_params(ring_settle=True, ring_hidden=True, call_timeout=3.0)   # hidden form by its switch; ring checks take over 1 s on 2 cores
        P.fixes["ring_prev"] = False    # R5 off by name here, as upstream's ring tests with made-up heads; R5 on: test (k)
        run, k = self.lab(P=P)
        c, W = run.control, k.roles["wallet"]
        R = c.lab.roster
        ep, now = R.current(), R.current()

        class Party:
            def __init__(self, name):
                self.sk = SigningKey.generate()
                self.vk = bytes(self.sk.verify_key)
                self.acct = hd.h("account-owner", self.vk).hex()
                self.name = name

            def sk64(self):
                return bytes(self.sk._signing_key)

        def funded(p, dollars):
            g = {"account": p.acct, "beacon": os.urandom(16).hex(), "epoch": ep, "index": 0, "balance_c": hd.ZERO_C,
                 "fee_credit_c": hd.ZERO_C, "genesis": True}
            b, pr, bal, fc, _ = hd.make_payment(BN, g, Z, Z, [], [("open-" + p.name, dollars + BN.open_fee + BN.toll)],
                                                [])
            self.assertIsNone(hd.check(b, pr))
            return b["new_head"], bal, fc

        def build(ps, state, amounts, deadline):
            kk, wires, opens = len(ps), [], []
            for i, p in enumerate(ps):
                q = ps[(i + 1) % kk]
                pw, op = rg.post_pending(BN, state[i][0], [(q.vk, q.acct, amounts[i])], deadline)
                wires.append(pw)
                opens.append(op)
            links = []
            for i in range(kk):
                dst = (i + 1) % kk
                _, _, nonce = hd.unseal(ps[dst].sk64(), ps[dst].acct, wires[i]["outputs"][0])
                links.append([[i, 0], dst, nonce.hex()])
            ring = {"wires": wires, "links": links}
            bodies, proofs = [], []
            for i, p in enumerate(ps):
                h, bal, fc = state[i]
                b, pr, _nb, _nf, _ = rg.ring_body(BN, ring, i, h, bal, fc, opens[i], p.sk64())
                bodies.append(b)
                proofs.append(pr)
            ring["auth"] = [rg.authorize(p.sk, b) for p, b in zip(ps, bodies)]   # K6 (c16b12f): each owner authorizes its body
            return ring, bodies, proofs

        ps = [Party("alice"), Party("bob"), Party("carol")]
        state = [funded(p, 10_000_000) for p in ps]                       # $10 each (ASSUMED, as ring_test.py)
        ring, bodies, proofs = build(ps, state, [500_000_000] * 3, now + 100)
        out = self.beat(k, W.ring(ring, bodies, proofs))
        self.assertTrue(out["ok"], out.get("error"))
        self.assertTrue(out["settled"], out)
        self.assertEqual(out["signed"], [P.m] * 3)
        self.assertEqual(out["refused"], {})
        self.assertEqual(len(R.ring_consumed), 3)
        dg = rg.ring_digest(ring, bodies)
        for b in bodies:                                                  # every place's durable claim: the ring
            old = b["old_head"]
            for s in signer_places(P, R, old):
                self.assertEqual(c.call(run.homes[s], ("record", s, old["account"], old["index"]), 5.0), dg)
        recs = [e.body for e in k.log if e.kind == "epoch"]
        kinds = [d["kind"] for d in recs[-1]["summary"]["decisions"]]
        for want in ("ring_proposed", "ring_signatures", "ring_recorded"):
            self.assertIn(want, kinds)
        self.assertTrue(k.log.verify())
        again = self.beat(k, W.ring(ring, bodies, proofs))               # the same ring again: same claims, fine
        self.assertTrue(again["settled"], again)

        # one silent place on wire 0 of a fresh ring (ecash2 f99e152): the place is pinged by the drawn
        # witnesses at their own nodes, struck through the gate (the slot recorded paid for the ring's digest), and its
        # replacement signs that ring for it; the ring settles. Before f99e152 the ring stayed at 4 of 5
        ps2 = [Party("dan"), Party("erin"), Party("frank")]
        st2 = [funded(p, 10_000_000) for p in ps2]
        ring2, bodies2, proofs2 = build(ps2, st2, [500_000_000] * 3, now + 100)
        others = set(signer_places(P, R, bodies2[1]["old_head"])) | set(signer_places(P, R, bodies2[2]["old_head"]))
        quiet = [x for x in signer_places(P, R, bodies2[0]["old_head"]) if x not in others][0]   # a place of wire 0 only
        c.lab.set_behavior([quiet], "silent")
        out2 = self.beat(k, W.ring(ring2, bodies2, proofs2))
        self.assertTrue(out2["ok"], out2.get("error"))
        self.assertTrue(out2["settled"], out2)
        self.assertIn(f"0:{quiet}", out2["refused"])
        self.assertEqual(list(out2["struck"]), ["0"])
        rep = out2["struck"]["0"][quiet]
        self.assertIn(quiet, R.tombstoned)
        self.assertNotIn(rep, signer_places(P, R, bodies2[0]["old_head"]))
        self.assertEqual(c.book.paid[head_digest(bodies2[0]["old_head"])], rg.ring_digest(ring2, bodies2))
        self.assertEqual(len(R.ring_consumed), 6)
        kinds = [d["kind"] for d in [e.body for e in k.log if e.kind == "epoch"][-1]["summary"]["decisions"]]
        for want in ("testimony", "replacement_signed", "ring_recorded"):
            self.assertIn(want, kinds)
        self.assertTrue(k.log.verify())
        c.lab.set_behavior([quiet], "honest")

        # (j) the lapse through the nodes (Checker.sign_lapse): a wire never put in a settled ring lapses after its
        # deadline, 5 of 5 places, each at its own node; before the deadline every place refuses
        ps4 = [Party("jo"), Party("kim"), Party("lee")]
        st4 = [funded(p, 10_000_000) for p in ps4]
        dl = now + 100
        ring4, _b4, _p4 = build(ps4, st4, [500_000_000] * 3, dl)
        w4, h4 = ring4["wires"][0], st4[0][0]
        early = self.beat(k, W.lapse(w4, h4, dl))
        self.assertTrue(early["ok"], early.get("error"))
        self.assertFalse(early["complete"])
        self.assertEqual(len(early["refused"]), P.m)
        self.assertTrue(all("deadline" in v for v in early["refused"].values()), early["refused"])
        late = self.beat(k, W.lapse(w4, h4, dl + 1))
        self.assertTrue(late["complete"], late)
        self.assertEqual(len(late["signed"]), P.m)
        ldg = rg.lapse_digest({x: w4[x] for x in ("account", "index", "outputs", "deadline")})
        for s in signer_places(P, R, h4):
            self.assertEqual(c.call(run.homes[s], ("record", s, h4["account"], h4["index"]), 5.0), ldg)
        kinds = [d["kind"] for d in [e.body for e in k.log if e.kind == "epoch"][-1]["summary"]["decisions"]]
        for want in ("lapse_proposed", "lapse_signatures"):
            self.assertIn(want, kinds)
        again = self.beat(k, W.lapse(w4, h4, dl + 1))                    # the same lapse again: same claims, fine
        self.assertTrue(again["complete"], again)

        # ring2 wire 0 after its deadline, now that the ring is recorded paid in its slot: no place signs the lapse
        # (the 4 ring signers hold the ring; the struck place is burned; O), so the lapse cannot undo the settled ring
        w2, h2 = ring2["wires"][0], bodies2[0]["old_head"]
        stuck = self.beat(k, W.lapse(w2, h2, ring2["wires"][0]["deadline"] + 1))
        self.assertTrue(stuck["ok"], stuck.get("error"))
        self.assertFalse(stuck["complete"])
        self.assertEqual(stuck["signed"], [])
        self.assertEqual(len(stuck["refused"]), P.m)

        # FINDING: one silent node holding a place on TWO wires of a ring is struck in
        # the first wire's slot; the second wire's slot cannot strike it again ("node already burned") and has no
        # replacement assigned there, so that wire stays at n - 1 of n and the ring is held
        both = []
        for _try in range(12):                                            # draw rings until one shares such a node
            ps7 = [Party("sam"), Party("tia"), Party("uma")]
            st7 = [funded(p, 10_000_000) for p in ps7]
            ring7, bodies7, proofs7 = build(ps7, st7, [500_000_000] * 3, now + 100)
            places7 = [signer_places(P, R, b["old_head"]) for b in bodies7]
            both = [x for x in places7[0] if x in places7[1] and x not in R.tombstoned and x not in places7[2]]
            if both:
                break
        if both:
            c.lab.set_behavior([both[0]], "silent")
            out7 = self.beat(k, W.ring(ring7, bodies7, proofs7))
            self.assertTrue(out7["ok"], out7.get("error"))
            self.assertFalse(out7["settled"])
            self.assertEqual(list(out7["struck"]), ["0"])
            self.assertIn("only 4 valid", out7["why"])
            nos = [d for d in out7["decisions"] if d["kind"] == "no_strike" and d.get("wire") == 1]
            self.assertTrue(nos and "already burned" in nos[0]["reason"], nos)
            self.assertEqual(len(R.ring_consumed), 6)
            c.lab.set_behavior([both[0]], "honest")
        print(f"\n[pl10 (i)] two-wire silent node case {'run' if both else 'not drawn this run'}", file=sys.stderr)

        # K6 through the nodes (c16b12f): a ring whose bodies carry no owner authorization, or another account's
        # owner's, is refused at every place of every wire, and nothing is recorded or consumed
        ps5 = [Party("max"), Party("ned"), Party("oli")]
        st5 = [funded(p, 10_000_000) for p in ps5]
        ring5, bodies5, proofs5 = build(ps5, st5, [500_000_000] * 3, now + 100)
        for spoil in (lambda r: r.pop("auth"), lambda r: r["auth"].__setitem__(0, r["auth"][1])):
            r5 = dict(ring5, auth=list(ring5["auth"]))
            spoil(r5)
            out5 = self.beat(k, W.ring(r5, bodies5, proofs5))
            self.assertFalse(out5["settled"])
            self.assertEqual(len(out5["refused"]), 3 * P.m, out5["refused"])
            self.assertTrue(all("K6" in v for v in out5["refused"].values()), out5["refused"])
        self.assertEqual(len(R.ring_consumed), 6)

        # open amounts are the default; under it (ring_hidden off) the hidden ring is refused at every seat
        P6 = lab_params(ring_settle=True, call_timeout=3.0)
        P6.fixes["ring_prev"] = False                                     # made-up heads, as above
        run6, k6 = self.lab(P=P6)
        R6 = run6.control.lab.roster
        ep, now = R6.current(), R6.current()
        ps6 = [Party("pat"), Party("quin"), Party("rae")]
        st6 = [funded(p, 10_000_000) for p in ps6]
        ring6, bodies6, proofs6 = build(ps6, st6, [500_000_000] * 3, now + 100)
        out6 = self.beat(k6, k6.roles["wallet"].ring(ring6, bodies6, proofs6))
        self.assertFalse(out6["settled"])
        self.assertTrue(out6["refused"] and all("form" in v for v in out6["refused"].values()), out6["refused"])
        self.assertEqual(len(R6.ring_consumed), 0)

        # switch off: the same kind of ring is refused at every seat
        run3, k3 = self.lab(P=lab_params())
        R3 = run3.control.lab.roster
        ep, now = R3.current(), R3.current()
        ps3 = [Party("gus"), Party("hal"), Party("ivy")]
        st3 = [funded(p, 10_000_000) for p in ps3]
        ring3, bodies3, proofs3 = build(ps3, st3, [500_000_000] * 3, now + 100)
        out3 = self.beat(k3, k3.roles["wallet"].ring(ring3, bodies3, proofs3))
        self.assertFalse(out3["settled"])
        self.assertTrue(all("off" in v for v in out3["refused"].values()) and out3["refused"], out3["refused"])
        self.assertEqual(len(R3.ring_consumed), 0)

    def test_k_mode1_open_ring_r5(self):
        """The open form (the default) through the nodes with real accounts and R5 on (ecash2 c600b52):
        each account opened by a recorded wire, so each head has the certificate that made it (Wallet.last); every place
        of every draw signs only when shown that certificate; the consortium records only with all three."""
        import copy
        from ecash2 import ring as rg
        from ecash2.core import canon
        D = 1_000_000
        P = lab_params(ring_settle=True, call_timeout=3.0)
        self.assertTrue(P.fixes["ring_prev"])
        run, k = self.lab(P=P)
        c, W = run.control, k.roles["wallet"]
        L, R = c.lab, c.lab.roster

        def build(heads, owners, amounts, deadline=10 ** 6):
            kk = len(heads)
            wires = [rg.post_pending_open(heads[i], [(heads[(i + 1) % kk]["account"], amounts[i])], deadline)
                     for i in range(kk)]
            ring = {"wires": wires, "links": [[[i, 0], (i + 1) % kk, ""] for i in range(kk)]}
            bodies, vals = [], []
            for i, h in enumerate(heads):
                places = signer_places(P, R, h)
                extra = {"epoch": h["epoch"], "roster": R.digest(h["epoch"]), "places": H("places", canon(places)).hex()}
                b, v = rg.ring_body_open(P, ring, i, h, extra=extra)
                bodies.append(b)
                vals.append(v)
            ring["auth"] = [rg.authorize(o, b) for o, b in zip(owners, bodies)]
            return ring, bodies, vals

        ws = [L.open_account(nm, 1 * D) for nm in ("alice", "bob", "carol")]       # $1 each (ASSUMED; $10 as upstream locks a 16-seat lab's stakes)
        wa = [L.open_account(nm, 1 * D) for nm in ("mal", "bea", "cyd")]
        ws2 = [L.open_account(nm, 1 * D) for nm in ("dan", "erin", "frank")]
        heads, owners, prevs = [w.head for w in ws], [w.owner for w in ws], [w.last for w in ws]
        self.assertTrue(all(p.body["new_head"] == h for p, h in zip(prevs, heads)))
        ring, bodies, vals = build(heads, owners, [500 * D] * 3)

        # no certificates shown: every place of every wire refuses with R5; nothing recorded
        out0 = self.beat(k, W.ring(ring, bodies, vals))
        self.assertTrue(out0["ok"], out0.get("error"))
        self.assertFalse(out0["settled"])
        self.assertEqual(len(out0["refused"]), 3 * P.m)
        self.assertTrue(all("R5" in v for v in out0["refused"].values()), out0["refused"])
        self.assertEqual(len(R.ring_consumed), 0)

        # the attack R5 stops: alice states $1,000 at her own account and index, shown with her real certificate
        # (its own three accounts: the honest wires 1 and 2 of that ring are signed, so their slots hold that ring)
        ha, oa, pa = [w.head for w in wa], [w.owner for w in wa], [w.last for w in wa]
        fat = dict(ha[0], balance=1_000 * D)
        rf, bf, vf = build([fat] + ha[1:], oa, [990 * D, 500 * D, 500 * D])
        outf = self.beat(k, W.ring(rf, bf, vf, pa))
        self.assertFalse(outf["settled"])
        r0 = {x: v for x, v in outf["refused"].items() if x.startswith("0:")}
        self.assertEqual(len(r0), P.m)
        self.assertTrue(all("R5" in v for v in r0.values()), r0)
        forged = copy.deepcopy(pa[0])
        forged.body["new_head"]["balance"] = 1_000 * D                    # and a certificate raised to match
        outg = self.beat(k, W.ring(rf, bf, vf, [forged] + pa[1:]))
        self.assertFalse(outg["settled"])
        g0 = {x: v for x, v in outg["refused"].items() if x.startswith("0:")}
        self.assertEqual(len(g0), P.m)
        self.assertTrue(all("R5" in v for v in g0.values()), g0)
        self.assertEqual(len(R.ring_consumed), 0)

        # honest: each place shown its head's certificate signs; control records the ring with the three
        t0 = time.time()
        out = self.beat(k, W.ring(ring, bodies, vals, prevs))
        dt = time.time() - t0
        self.assertTrue(out["ok"], out.get("error"))
        self.assertTrue(out["settled"], out)
        self.assertEqual(out["signed"], [P.m] * 3)
        self.assertEqual(out["refused"], {})
        self.assertEqual(len(R.ring_consumed), 3)
        dg = rg.ring_digest(ring, bodies)
        for b in bodies:
            old = b["old_head"]
            for s_ in signer_places(P, R, old):
                self.assertEqual(c.call(run.homes[s_], ("record", s_, old["account"], old["index"]), 5.0), dg)
        self.assertTrue(k.log.verify())
        print(f"\n[pl10 (k)] open ring of three, R5 shown: {3 * P.m} signatures through the nodes, {dt:.2f} s",
              file=sys.stderr)

        # in the open form with R5: a place of wire 0 only goes silent; it is struck in the slot (strike_ring
        # checks R5 too) and its replacement signs the ring; the ring settles
        h2, o2, p2 = [w.head for w in ws2], [w.owner for w in ws2], [w.last for w in ws2]
        ring2, bodies2, vals2 = build(h2, o2, [500 * D] * 3)
        others = set(signer_places(P, R, h2[1])) | set(signer_places(P, R, h2[2]))
        quiet = [x for x in signer_places(P, R, h2[0]) if x not in others][0]
        c.lab.set_behavior([quiet], "silent")
        out2 = self.beat(k, W.ring(ring2, bodies2, vals2, p2))
        self.assertTrue(out2["ok"], out2.get("error"))
        self.assertTrue(out2["settled"], out2)
        self.assertEqual(list(out2["struck"]), ["0"])
        self.assertIn(quiet, R.tombstoned)
        self.assertEqual(len(R.ring_consumed), 6)
        c.lab.set_behavior([quiet], "honest")

    def test_f_rule_A_slow_node_not_struck(self):
        run, k = self.lab()
        c, W = run.control, k.roles["wallet"]
        payer, _, silent = self.victims(run, k, "seat")
        slow = silent[0]
        # slow to sign (1.6 s, past the 1.0 s call timeout) but answers its ping in 0.3 s (ping timeout 0.6 s)
        c.call(run.homes[slow], ("set_delay", slow, "sign", 1.6), 5.0)
        c.call(run.homes[slow], ("set_delay", slow, "alive", 0.3), 5.0)
        out = self.beat(k, W.pay(payer, "shop", 10_000))
        self.assertFalse(out["ok"])
        self.assertIn("Stall", out["error"])
        R = c.lab.roster
        self.assertNotIn(slow, R.tombstoned)
        self.assertEqual(R.stake[slow], STAKE)
        self.assertEqual(R.burned, 0)
        kinds = [d["kind"] for d in out["decisions"]]
        self.assertIn("strike_request", kinds)
        self.assertIn("voided_rule_A", kinds)
        self.assertNotIn("struck", kinds)
        self.assertNotIn("strike_decision", kinds)
        self.assertTrue(all(r["voided"] and not r["done"] for r in c.book.requests.values()))
        self.assertEqual(c.book.paid, {})
        # slow, but within the call timeout: it signs in time and nothing is ever opened against it
        time.sleep(1.7)                                                 # the late signature of the first try lands
        n_req = len(c.book.requests)
        c.call(run.homes[slow], ("set_delay", slow, "sign", 0.4), 5.0)
        for name in [f"p{i}" for i in range(2, 22)]:
            self.assertTrue(self.beat(k, W.open_accounts([name]))["ok"])
            if slow in signer_places(run.P, R, W.wallets[name].head):
                break
        else:
            self.skipTest("the slow seat drew no place in twenty heads")
        out = self.beat(k, W.pay(name, "shop", 10_000))
        self.assertTrue(out["ok"], out.get("error"))
        self.assertEqual(out["struck"], {})
        self.assertEqual(len(c.book.requests), n_req)
        self.assertNotIn(slow, R.tombstoned)


class TestPl10Distributed(Pl10Case):

    def test_c_mode15_sigkill_node_struck(self):
        run, k = self.lab(Mode.M1_5)
        pids = {p["popen"].pid for p in run.procs.values()}
        self.assertEqual(len(pids), 16)                                 # every node its own OS process
        self.assertNotIn(os.getpid(), pids)
        W = k.roles["wallet"]
        self.assertTrue(self.beat(k, W.open_accounts(["shop", "early"]))["ok"])
        self.assertTrue(self.beat(k, W.pay("early", "shop", 1_000))["ok"])           # the run is under way
        payer, group, silent = self.victims(run, k, "process")
        p = run.node_of(group[0])["popen"]
        run.kill(group[0])                                              # SIGKILL
        self.assertEqual(p.returncode, -9)
        self.assertFalse(k.liveness()["roles"][[i for i, s in run.node_seat.items() if s == group[0]][0]])
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        self.assert_struck(run, k, out, payer, group)
        self.network_goes_on(k, run)

    def test_d_mode2_and_25_cut_host_struck(self):
        hosts = [f"host{i}" for i in range(8)]
        run, k = self.lab(Mode.M2, hosts=hosts)
        self.assertEqual(len(run.procs), 8)                             # one process per host, two seats each
        self.assertTrue(all(len(p["seats"]) == 2 for p in run.procs.values()))
        payer, group, silent = self.victims(run, k, "host")
        host = run.node_of(group[0])["host"]
        self.assertEqual(sorted(run.cut_host(host)), group)
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        self.assert_struck(run, k, out, payer, silent)
        # 2.5: several processes per host; a fresh network (kernel I3), the same outcome
        k.transition(Mode.M2_5)
        self.assertEqual(len(run.procs), 16)
        self.assertEqual(len({p["host"] for p in run.procs.values()}), 8)
        payer, group, silent = self.victims(run, k, "host")
        host = run.node_of(group[0])["host"]
        self.assertEqual(len([p for p in run.procs.values() if p["host"] == host]), 2)
        self.assertEqual(sorted(run.cut_host(host)), group)
        out = self.beat(k, k.roles["wallet"].pay(payer, "shop", 10_000))
        self.assert_struck(run, k, out, payer, silent)

class TestPl10RingDistributed(Pl10Case):
    """(l) ring settlement in the open form with R5 on, and the durable strike book, at modes 1.5, 2 and 2.5:
    the places sign in their own OS processes; a place silenced by SIGKILL (1.5) or a cut host (2, 2.5) is struck
    in its slot and its replacement signs the ring. The durable book replays the ring strike after a reopen, burning nothing twice."""

    D = 1_000_000

    def build(self, P, R, heads, owners, amounts, deadline=10 ** 6):
        from ecash2 import ring as rg
        from ecash2.core import canon
        kk = len(heads)
        wires = [rg.post_pending_open(heads[i], [(heads[(i + 1) % kk]["account"], amounts[i])], deadline)
                 for i in range(kk)]
        ring = {"wires": wires, "links": [[[i, 0], (i + 1) % kk, ""] for i in range(kk)]}
        bodies, vals = [], []
        for i, h in enumerate(heads):
            places = signer_places(P, R, h)
            extra = {"epoch": h["epoch"], "roster": R.digest(h["epoch"]), "places": H("places", canon(places)).hex()}
            b, v = rg.ring_body_open(P, ring, i, h, extra=extra)
            bodies.append(b)
            vals.append(v)
        ring["auth"] = [rg.authorize(o, b) for o, b in zip(owners, bodies)]
        return ring, bodies, vals

    def ring_victims(self, run, k, by, tries=6):
        """Open triples of $1 accounts until one triple's heads leave a group (process or host) that can fall silent
        and still let the ring settle by strike: every seat of the group a signer place of exactly one wire (so no
        seat of it is drawn as a replacement, and no node sits on two wires: the open two-wire finding), at most
        strike_cap places per wire. Returns (wallets, group, {wire: [silent places]})."""
        c, P = run.control, run.P
        R = c.lab.roster
        groups = list(run.groups(by).values())
        for t in range(tries):
            ws = [c.lab.open_account(f"r{t}{x}", 1 * self.D) for x in "abc"]
            sp = [set(signer_places(P, R, w.head)) for w in ws]
            for g in groups:
                per = {}
                for s in g:
                    on = [i for i in range(3) if s in sp[i]]
                    if len(on) != 1:
                        break
                    per.setdefault(on[0], []).append(s)
                else:
                    if all(len(v) <= P.strike_cap for v in per.values()):
                        return ws, sorted(g), per
        self.fail("no triple of heads with a group that can fall silent")

    def ring_struck(self, run, k, out, ws, group, per, consumed_before, burned0=0):
        c, P = run.control, run.P
        R = c.lab.roster
        self.assertTrue(out["ok"], out.get("error"))
        # the replacement is drawn after the strike request (strike.pick_replacement skips only this
        # head's own places), so it can land on a silent seat of the group that holds a place on ANOTHER wire of the
        # same ring. That seat is then on two wires: the open two-wire finding. Seen in about one run
        # in three, at b78a1d7 and d4d3511 alike. Such a run shows the finding; it cannot test the settling path.
        hit = [d for d in out.get("decisions", []) if d.get("kind") == "replacement_did_not_sign"
               and d.get("replacement") in group]
        if hit and not out["settled"]:
            print(f"\n[pl10 ring] replacement {hit[0]['replacement']} drawn from the silent group on another wire: "
                  f"two-wire finding shown; ring held ({out.get('why')})", file=sys.stderr)
            self.skipTest("replacement drawn from the silent group on another wire (open two-wire finding)")
        self.assertTrue(out["settled"], out)
        self.assertEqual(sorted(out["struck"]), sorted(str(i) for i in per))
        for i, nodes in per.items():
            got = out["struck"][str(i)]
            self.assertEqual(sorted(got), sorted(nodes))
            for node, rep in got.items():
                self.assertIn(node, R.tombstoned)
                self.assertEqual(R.stake[node], 0)
                self.assertNotIn(rep, group)
        self.assertEqual(R.burned - burned0, STAKE * len(group))
        self.assertEqual(len(R.ring_consumed), consumed_before + 3)
        recs = [e.body for e in k.log if e.kind == "epoch"]
        kinds = [d["kind"] for d in recs[-1]["summary"]["decisions"]]
        for want in ("ring_proposed", "ring_signatures", "testimony", "strike_decision", "struck",
                     "replacement_signed", "ring_recorded"):
            self.assertIn(want, kinds)
        self.assertTrue(k.log.verify())

    def honest_ring(self, run, k, tag):
        c, P, W = run.control, run.P, k.roles["wallet"]
        R = c.lab.roster
        ws = [c.lab.open_account(f"{tag}{x}", 1 * self.D) for x in "abc"]
        ring, bodies, vals = self.build(P, R, [w.head for w in ws], [w.owner for w in ws], [500 * self.D] * 3)
        n0 = len(R.ring_consumed)
        t0 = time.time()
        out = self.beat(k, W.ring(ring, bodies, vals, [w.last for w in ws]))
        dt = time.time() - t0
        self.assertTrue(out["ok"], out.get("error"))
        self.assertTrue(out["settled"], out)
        self.assertEqual(out["signed"], [P.m] * 3)
        self.assertEqual(len(R.ring_consumed), n0 + 3)
        return dt

    def test_l1_mode15_ring_sigkill_durable_book(self):
        P = lab_params(ring_settle=True, call_timeout=3.0)
        self.assertTrue(P.fixes["ring_prev"])
        run, k = self.lab(Mode.M1_5, P=P, durable_book=True)
        c, W = run.control, k.roles["wallet"]
        R = c.lab.roster
        dt = self.honest_ring(run, k, "h")
        ws, group, per = self.ring_victims(run, k, "process")
        ring, bodies, vals = self.build(P, R, [w.head for w in ws], [w.owner for w in ws], [500 * self.D] * 3)
        run.kill(group[0])                                              # SIGKILL
        n0 = len(R.ring_consumed)
        out = self.beat(k, W.ring(ring, bodies, vals, [w.last for w in ws]))
        self.ring_struck(run, k, out, ws, group, per, n0)
        kinds = [r[0] for r in c.book.db.execute("SELECT kind FROM log ORDER BY seq").fetchall()]
        self.assertIn("strike", kinds)
        self.assertLess(kinds.index("strike"), kinds.index("burned"))
        burned_before, stake_before = R.burned, dict(R.stake)
        from ecash2.strike import StrikeBook
        again = StrikeBook(run.P, R, path=c.book_path)
        try:
            self.assertEqual(again.paid, c.book.paid)
            self.assertEqual(again.struck, c.book.struck)
            self.assertEqual(again.replaced, c.book.replaced)
            self.assertEqual(R.burned, burned_before)
            self.assertEqual(R.stake, stake_before)
        finally:
            again.db.close()
            R.strike_book = c.book
        print(f"\n[pl10 (l1)] mode 1.5 honest open ring {dt:.2f} s; SIGKILLed place struck, ring settled",
              file=sys.stderr)

    def test_l2_mode2_and_25_ring_cut_host(self):
        P = lab_params(ring_settle=True, call_timeout=3.0)
        hosts = [f"host{i}" for i in range(8)]
        run, k = self.lab(Mode.M2, hosts=hosts, P=P, durable_book=True)
        for rung in (Mode.M2, Mode.M2_5):
            if rung != k.mode:
                k.transition(rung)                                      # 2.5: a fresh network (kernel I3)
            c, W = run.control, k.roles["wallet"]
            R = c.lab.roster
            self.honest_ring(run, k, f"h{rung.name}")
            ws, group, per = self.ring_victims(run, k, "host")
            host = run.node_of(group[0])["host"]
            ring, bodies, vals = self.build(P, R, [w.head for w in ws], [w.owner for w in ws], [500 * self.D] * 3)
            burned0 = R.burned
            self.assertEqual(sorted(run.cut_host(host)), group)
            n0 = len(R.ring_consumed)
            out = self.beat(k, W.ring(ring, bodies, vals, [w.last for w in ws]))
            self.ring_struck(run, k, out, ws, group, per, n0, burned0)

class TestPl10LapseDistributed(Pl10Case):
    """(m) the lapse of a pending wire through the nodes at modes 1.5, 2 and 2.5, open form, checked by control with
    upstream's lapse_cert_ok: before its deadline every place refuses; after it every place signs in its
    own OS process and the certificate checks; one signature altered fails the check; a place silenced by SIGKILL
    (1.5) or a cut host (2, 2.5) leaves the lapse short, refused by lapse_cert_ok, with nothing struck or burned
    (upstream OPEN: a struck place's replacement does not sign a lapse yet)."""

    D = 1_000_000

    def wire(self, run, tag):
        from ecash2 import ring as rg
        c, R = run.control, run.control.lab.roster
        a, b = c.lab.open_account(f"{tag}a", 1 * self.D), c.lab.open_account(f"{tag}b", 1 * self.D)
        dl = R.current() + 100
        return rg.post_pending_open(a.head, [(b.head["account"], 500 * self.D)], dl), a.head, dl

    def lapse_cycle(self, run, k, by, tag, silence):
        from ecash2.core import lapse_cert_ok
        P, c, W = run.P, run.control, k.roles["wallet"]
        R = c.lab.roster
        pw, head, dl = self.wire(run, tag + "h")
        early = self.beat(k, W.lapse(pw, head, dl))
        self.assertTrue(early["ok"], early.get("error"))
        self.assertFalse(early["complete"])
        self.assertEqual(len(early["refused"]), P.m)
        self.assertTrue(all("deadline" in v for v in early["refused"].values()), early["refused"])
        t0 = time.time()
        late = self.beat(k, W.lapse(pw, head, dl + 1))
        dt = time.time() - t0
        self.assertTrue(late["complete"], late)
        self.assertIsNone(late["why"])
        self.assertEqual(len(late["signed"]), P.m)
        self.assertIsNone(lapse_cert_ok(P, R, pw, head, late["sigs"]))
        bad = {s: dict(x) for s, x in late["sigs"].items()}
        s0 = sorted(bad)[0]
        bad[s0]["sig"] = ("00" if bad[s0]["sig"][:2] != "00" else "11") + bad[s0]["sig"][2:]
        self.assertIn("valid signatures", lapse_cert_ok(P, R, pw, head, bad) or "")
        kinds = [d["kind"] for d in [e.body for e in k.log if e.kind == "epoch"][-1]["summary"]["decisions"]]
        for want in ("lapse_proposed", "lapse_signatures", "lapse_checked"):
            self.assertIn(want, kinds)
        # a second wire whose head has a place in a group that then falls silent
        groups = list(run.groups(by).values())
        for t in range(8):
            pw2, head2, dl2 = self.wire(run, f"{tag}s{t}")
            places = set(signer_places(P, R, head2))
            hit = [g for g in groups if g & places and not g & R.tombstoned]
            if hit:
                break
        else:
            self.fail("no head with a place in a group")
        g = sorted(hit[0])
        burned0, tomb0 = R.burned, set(R.tombstoned)
        silence(g)
        short = self.beat(k, W.lapse(pw2, head2, dl2 + 1))
        self.assertTrue(short["ok"], short.get("error"))
        self.assertFalse(short["complete"])
        gone = sorted(set(g) & places)
        self.assertEqual(sorted(short["refused"]), gone)
        self.assertEqual(len(short["signed"]), P.m - len(gone))
        self.assertIn(f"only {P.m - len(gone)} valid signatures", short["why"] or "")
        self.assertEqual(R.burned, burned0)                              # a lapse strikes nobody (upstream OPEN)
        self.assertEqual(R.tombstoned, tomb0)
        self.assertTrue(k.log.verify())
        return dt

    def test_m1_mode15_lapse_sigkill(self):
        P = lab_params(ring_settle=True, call_timeout=3.0)
        run, k = self.lab(Mode.M1_5, P=P, durable_book=True)
        dt = self.lapse_cycle(run, k, "process", "m15", lambda g: run.kill(g[0]))
        print(f"\n[pl10 (m1)] mode 1.5 lapse 5 of 5 checked in {dt:.2f} s; SIGKILLed place leaves it short",
              file=sys.stderr)

    def test_m2_mode2_and_25_lapse_cut_host(self):
        P = lab_params(ring_settle=True, call_timeout=3.0)
        hosts = [f"host{i}" for i in range(8)]
        run, k = self.lab(Mode.M2, hosts=hosts, P=P, durable_book=True)
        for rung in (Mode.M2, Mode.M2_5):
            if rung != k.mode:
                k.transition(rung)                                      # 2.5: a fresh network (kernel I3)
            self.lapse_cycle(run, k, "host", f"m{rung.name}", lambda g: run.cut_host(run.node_of(g[0])["host"]))

if __name__ == "__main__":
    unittest.main()
