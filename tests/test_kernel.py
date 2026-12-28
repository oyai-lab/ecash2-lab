
import unittest
from protocol_lab.kernel import Kernel, Mode, RoleSpec, TransitionError, is_simulated
from protocol_lab.demo_roles import CounterRole

def mk(hosts=("hostA","hostB"), n=4):
    specs = [RoleSpec("counter", f"c{i}", lambda i=i: CounterRole(f"c{i}")) for i in range(n)]
    return Kernel(specs, hosts, clock=lambda: 0.0)

class TestLadder(unittest.TestCase):
    def test_I1_one_rung_only(self):
        k = mk()
        with self.assertRaises(TransitionError): k.transition(Mode.M2)
        k.transition(Mode.M1_5); k.transition(Mode.M2); k.transition(Mode.M2_5)
        self.assertEqual(k.mode, Mode.M2_5)
    def test_I3_sim_never_promotes(self):
        k = mk()
        k.heartbeat(); k.heartbeat(); k.transition(Mode.M1_5); k.heartbeat()
        self.assertEqual(k.epoch, 3)
        k.transition(Mode.M2)
        self.assertEqual(k.epoch, 0)
        self.assertFalse(any(r.snapshot()["simulated"] for r in k.roles.values()))
    def test_I4_same_contract_every_mode(self):
        k = mk()
        shapes = set()
        for m in (Mode.M1, Mode.M1_5, Mode.M2, Mode.M2_5):
            if m != Mode.M1: k.transition(m)
            shapes.add(tuple(sorted(next(iter(k.placements.values())).__dict__.keys())))
        self.assertEqual(len(shapes), 1)
        k.transition(Mode.M2)  # back down
        hosts = {p.host for p in k.placements.values()}
        self.assertEqual(hosts, {"hostA","hostB"})
    def test_I5_evidence_chain(self):
        k = mk(); k.heartbeat(); k.transition(Mode.M1_5); k.heartbeat()
        self.assertTrue(k.log.verify()); self.assertEqual(len(k.log), 4)
        items = list(k.log); items[1] = items[1].__class__(1, items[1].prev, "epoch", {"tampered": 1}, 0.0)
        k.log._items = items
        self.assertFalse(k.log.verify())
    def test_placement_2_5_multiple_processes_per_host(self):
        k = mk(n=6)
        for m in (Mode.M1_5, Mode.M2, Mode.M2_5): k.transition(m)
        procs = {(p.host, p.process) for p in k.placements.values()}
        self.assertEqual(len(procs), 6)
        self.assertTrue(any(p.process != "p0" for p in k.placements.values()))

if __name__ == "__main__": unittest.main()
