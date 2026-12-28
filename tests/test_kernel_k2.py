"""Kernel revision k2: one test per change (F05–F08; I7). tests/test_kernel.py must keep passing beside these."""
import unittest
from protocol_lab.kernel import (Kernel, Mode, RoleSpec, Placement, Dispatch,
                                 TransitionError, AuthorityError, StepError)
from protocol_lab.demo_roles import CounterRole


class Failing(CounterRole):
    def step(self, epoch, dispatch=None):
        out = super().step(epoch, dispatch)
        if self.count == 2:
            raise ConnectionRefusedError("role unreachable")
        return out


def mk(n=3, role=CounterRole):
    specs = [RoleSpec("counter", f"c{i}", lambda i=i: role(f"c{i}")) for i in range(n)]
    return Kernel(specs, ["hostA", "hostB"], clock=lambda: 0.0)


def climb(k):
    for m in (Mode.M1_5, Mode.M2, Mode.M2_5):
        k.transition(m)


class TestKernelK2(unittest.TestCase):

    def test_F05_returned_result_and_iterated_bodies_are_detached(self):
        k = mk()
        head0 = k.log.head
        out = k.heartbeat()
        head1 = k.log.head
        out["c0"]["count"] = 999; out["c0"]["extra"] = True
        rec = list(k.log)[-1]
        self.assertEqual(rec.body["summary"]["c0"]["count"], 1)
        self.assertNotIn("extra", rec.body["summary"]["c0"])
        self.assertEqual(k.log.head, head1)
        b = rec.body; b["summary"] = "changed"                          # a body handed out is a copy
        self.assertEqual(list(k.log)[-1].body["summary"]["c0"]["count"], 1)
        self.assertTrue(k.log.verify()); self.assertTrue(k.log.verify(head=head1)); self.assertFalse(k.log.verify(head=head0))
        # a rewritten tail that re-links itself passes chain consistency and fails against the trusted head
        items = list(k.log); last = items[-1]
        items[-1] = last.__class__(last.seq, last.prev, last.kind, '{"rewritten":1}', last.ts)
        k.log._items = items
        self.assertTrue(k.log.verify()); self.assertFalse(k.log.verify(head=head1))

    def test_F06_snapshot_is_detached_from_live_placement_and_roles(self):
        k = mk()
        view = k.snapshot()
        view["placements"]["c0"]["host"] = "unissued-host"; view["roles"]["c0"]["count"] = 42
        self.assertEqual(k.placements["c0"].host, "local")
        self.assertEqual(k.roles["c0"].snapshot()["count"], 0)
        self.assertIsNot(view["placements"]["c0"], k.placements["c0"].__dict__)

    def test_F07_I7_role_steps_only_under_the_open_dispatch(self):
        k = mk(); climb(k)
        r = k.roles["c0"]
        with self.assertRaises(AuthorityError):
            r.step(1)                                                  # direct public step, no dispatch
        with self.assertRaises(AuthorityError):
            r.step(1, Dispatch(1, "2.5", "control", 1))                # a constructed dispatch is not the open one
        self.assertEqual(r.count, 0)
        out = k.heartbeat("control")
        self.assertEqual(out["c0"]["count"], 1)
        stale = None
        class Grab(CounterRole):
            def step(s, epoch, dispatch=None):
                nonlocal stale; stale = dispatch; return super().step(epoch, dispatch)
        k2 = mk(role=Grab); k2.heartbeat()
        with self.assertRaises(AuthorityError):
            k2.roles["c0"].step(1, stale)                               # replay of a closed dispatch
        with self.assertRaises(AuthorityError):
            k2.roles["c0"].step(2, stale)
        self.assertEqual(k2.roles["c0"].count, 1)

    def test_F02_I7_role_starts_only_under_an_issued_placement(self):
        k = mk(); k.transition(Mode.M1_5); k.transition(Mode.M2)
        r = k.roles["c0"]; ctx = r.ctx
        issued = k.placements["c0"]
        unissued = Placement(issued.role, issued.instance, "unissued-simhost", issued.process, True)
        r.stop()
        with self.assertRaises(AuthorityError):
            r.start(unissued, ctx)
        r.start(issued, ctx)                                           # restart under the issued placement is allowed
        self.assertFalse(r.placement.simulated)

    def test_F08_partial_heartbeat_is_journaled_then_raised(self):
        k = mk(role=Failing)
        k.heartbeat()
        n = len(k.log)
        with self.assertRaises(StepError) as cm:
            k.heartbeat()
        self.assertEqual(sorted(cm.exception.failed), ["c0", "c1", "c2"])
        self.assertEqual(len(k.log), n + 1)
        rec = list(k.log)[-1]
        self.assertEqual(rec.kind, "epoch"); self.assertEqual(rec.body["epoch"], 2)
        self.assertEqual(rec.body["failed"], ["c0", "c1", "c2"])
        self.assertTrue(rec.body["summary"]["c0"]["step_failed"])
        self.assertEqual(k.epoch, 2)                                    # the epoch stands; the record says who advanced
        self.assertTrue(k.log.verify())
        out = k.heartbeat()                                             # recovery: the next heartbeat
        self.assertEqual(out["c0"]["count"], 3)

    def test_I5_every_state_change_one_record(self):
        k = mk()
        n0 = len(k.log)
        k.heartbeat(); k.transition(Mode.M1_5); k.heartbeat(); k.transition(Mode.M1)
        self.assertEqual(len(k.log) - n0, 4)
        self.assertEqual([e.kind for e in k.log], ["boot", "epoch", "transition", "epoch", "transition"])


if __name__ == "__main__":
    unittest.main()
