import dataclasses
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from ecash2 import core
from ecash2.recursive import hook
from ecash2.recursive.pq import PqStep
from ecash2.recursive.test_pq_tier import WIDE, payment

def params(**kw):
    P = core.default_params()
    fields = {f.name for f in dataclasses.fields(P)}
    return dataclasses.replace(P, **{k: v for k, v in kw.items() if k in fields})

def main():
    ok = 0
    pre = core.seed_preset("intro126")
    cases = [("intro126", params(**pre)), ("default", core.default_params()),
             ("banknote", params(profile="banknote")), ("tiers_2800", params(**{**pre, "profile": "tiers_2800"})),
             ("intro126 hidden_toll", params(**{**pre, "hidden_amounts": True, "hidden_toll": True, "hidden_toll_compact": True}))]
    for name, P in cases:
        spec = hook.tier_spec_for(P)
        top = len(spec.split(":")[0].split(","))
        s = PqStep(WIDE, queries=8, tier=spec)
        try:
            floor, num, den = (int(x) for x in spec.split(":")[1:4])
            hi = int(spec.split(":")[0].split(",")[-1].split("-")[1])
            least = floor + -(-num * hi // den)
            st, pr = s.prove(payment(hi, least), top)
            assert s.check(st, pr), name
            ok += 1
            print(f"PASS {name}: {spec}; the top band's top ({hi}) proves on tier {top}")
        finally:
            s.close()
    print(f"test_tier_params: {ok} of {len(cases)}")
    return ok == len(cases)

if __name__ == "__main__":
    sys.exit(0 if main() else 1)
