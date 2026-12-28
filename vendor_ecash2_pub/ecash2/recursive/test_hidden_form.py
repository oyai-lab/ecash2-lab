import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pq import P_KB, PqError, PqStep
from test_pq import payment, v8

ok, fails = 0, []

def t(name, cond):
    global ok
    if cond:
        ok += 1
    else:
        fails.append(name)
    print(("PASS " if cond else "FAIL ") + name)

def main():
    s = PqStep()
    try:
        nums = payment()
        st, pay, parts = s.statement(nums)
        acct = s.accountkc(v8(7), s.keyc(v8(8)))
        beacon, index, epoch, fee = v8(9), 5 + 1, 3, 3
        pub = (acct + beacon + [index, epoch] + parts["bal_c"] + parts["fc_c"] + [fee] + parts["out"]
               + parts["folds"][0] + parts["folds"][1] + parts["tags"][0] + parts["tags"][1])
        d = s.headdigest(pub)
        t("headdigest of the public parts is the step's d_new", d == list(st[8:16]))
        st_p, proof = s.prove(nums)
        t("the proof checks against that statement", st_p == st and s.check(st, proof))
        t("an empty slot opened in the clear gives the note the proof hashed",
          s.note(acct, 0, v8(6)) == parts["folds"][1])
        t("a slot with money does not open as empty", s.note(acct, 0, v8(5)) != parts["folds"][0])
        for name, i in (("balance commitment", 18), ("fee-credit commitment", 26), ("fee", 34),
                        ("output note", 35), ("fold note", 43), ("fold tag", 67)):
            q = list(pub)
            q[i] = (q[i] + 1) % P_KB
            t(f"a changed {name} gives another d_new", s.headdigest(q) != d)
        try:
            s.note(acct, -1, v8(6))
            t("a negative amount is refused by note", False)
        except PqError:
            t("a negative amount is refused by note", True)
        nums2 = payment(amount=2000)
        st2, _, parts2 = s.statement(nums2)
        t("another amount gives another output note and d_new", parts2["out"] != parts["out"] and st2[8:16] != st[8:16])
        t("field lengths do not depend on the amount",
          all(len(parts[k]) == len(parts2[k]) for k in ("bal_c", "fc_c", "out")))
    finally:
        s.close()
    print(f"test_hidden_form: {ok} of {ok + len(fails)} passed")
    sys.exit(1 if fails else 0)

if __name__ == "__main__":
    main()
