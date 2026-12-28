import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
from ecash2.core import Params
from ecash2.recursive import hook

def body(outs, folds, index=5, genesis=False, fc_old=100, fc_new=99):
    old = {"index": index, "balance": 5_000, "fee_credit": fc_old}
    if genesis:
        old["genesis"] = True
    return {"old_head": old, "new_head": {"index": index + 1, "balance": 5_000, "fee_credit": fc_new},
            "outputs": outs, "folds": folds, "fee": 3}

def main():
    P = Params()
    cases = [
        ("fold on arrival, one fold", body([], [{"amount": 250}]), None),
        ("fold on arrival, two folds", body([], [{"amount": 250}, {"amount": 40}]), None),
        ("one output", body([{"amount": 1_200, "payee": "x"}], [{"amount": 250}]), None),
        ("opening, no output", body([], [{"amount": 10_000}], index=0, genesis=True, fc_old=0, fc_new=1_000), None),
        ("two outputs", body([{"amount": 1, "payee": "x"}] * 2, []), "two or more outputs"),
        ("three folds, no output", body([], [{"amount": 1}] * 3), "more than two folds"),
        ("fold on arrival, fee credit rising", body([], [{"amount": 250}], fc_new=150), "a fee credit that rises"),
    ]
    ok = 0
    for name, b, want in cases:
        got = hook.scope_why(P, b)
        print(("PASS" if got == want else "FAIL"), name, repr(got))
        ok += got == want
    print(f"test_scope: {ok} of {len(cases)}")
    sys.exit(0 if ok == len(cases) else 1)

if __name__ == "__main__":
    main()
