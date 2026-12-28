import os
import subprocess
import threading
import time
from concurrent.futures import Future

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "native", "target", "release", "pqstep")
P_KB = 2**31 - 2**24 + 1
BANKNOTE_CAP = 2_800_000_000

class PqError(Exception):
    pass

PAY_INTS = (24, 25, 26, 35, 52, 53, 62, 71, 80, 89, 98)

def _payment_ok(numbers: list[int]) -> None:
    if len(numbers) != 107 or any(type(x) is not int for x in numbers) or \
            any(not (0 <= x < (2**63 if i in PAY_INTS else P_KB)) for i, x in enumerate(numbers)):
        raise PqError("a payment is 107 values: 11 integers in [0, 2**63), the rest field values")

def tier_spec(bands, floor: int, num: int, den: int, bits: int) -> str:

    vals = [floor, num, den, bits] + [x for b in bands for x in b]
    if not bands or any(type(x) is not int or x < 0 for x in vals):
        raise PqError("a tier rule is bands and four non-negative integers")
    return ",".join(f"{lo}-{hi}" for lo, hi in bands) + f":{floor}:{num}:{den}:{bits}"

class PqStep:
    def __init__(self, cap: int = BANKNOTE_CAP, queries: int | None = None, binary: str = BIN, suite: str = "p2",
                 tier: str | None = None):

        if suite not in ("p2", "b3"):
            raise PqError("suite is p2 or b3")
        if tier is not None and (not isinstance(tier, str) or not tier or any(c.isspace() for c in tier)):
            raise PqError("tier is a rule string")
        args = [binary, str(cap)]
        if queries or suite != "p2" or tier is not None:
            args.append(str(queries))
        if suite != "p2" or tier is not None:
            args.append(suite)
        if tier is not None:
            args.append("tier=" + tier)
        self.suite = suite
        self.tier = tier
        self.p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        self.lock = threading.Lock()
        self.held = threading.local()

    def _ask(self, line: str) -> list[str]:
        with self.lock:
            t0 = time.monotonic()
            self.p.stdin.write(line + "\n")
            self.p.stdin.flush()
            out = self.p.stdout.readline()
            self.held.s = time.monotonic() - t0
        if not out:
            raise PqError("pqstep closed")
        parts = out.split()
        if parts[0] != "ok":
            raise PqError(out.strip())
        return parts[1:]

    def verifier(self) -> bytes:
        return bytes.fromhex(self._ask("verifier")[0])

    def _tiered(self, numbers: list[int], tier: int | None) -> list[int]:

        if self.tier is None:
            if tier is not None:
                raise PqError("this step has no tier rule; a tier was given")
            return list(numbers)
        if type(tier) is not int or not 0 <= tier < 2**16:
            raise PqError("a tier leaf takes the line's tier")
        return list(numbers) + [tier]

    def prove(self, numbers: list[int], tier: int | None = None) -> tuple[list[int], bytes]:
        _payment_ok(numbers)
        r = self._ask("prove " + " ".join(map(str, self._tiered(numbers, tier))))
        return [int(x) for x in r[:17]], bytes.fromhex(r[17])

    def statement(self, numbers: list[int], tier: int | None = None) -> tuple[list[int], list[int], dict]:

        _payment_ok(numbers)
        r = [int(x) for x in self._ask("statement " + " ".join(map(str, self._tiered(numbers, tier))))]
        if len(r) != 81:
            raise PqError("statement: 81 values expected")
        part = lambda i: r[17 + 8 * i:25 + 8 * i]
        return r[:17], part(0), {"bal_c": part(1), "fc_c": part(2), "out": part(3), "folds": [part(4), part(5)],
                                 "tags": [part(6), part(7)]}

    def opendigest(self, numbers: list[int]) -> list[int]:

        if len(numbers) != 20 or any(not (0 <= x < P_KB) for x in numbers[:16]) or \
                any(not (0 <= x < 2**63) for x in numbers[16:]):
            raise PqError("an open head is 20 values")
        return [int(x) for x in self._ask("opendigest " + " ".join(map(str, numbers)))]

    def opennew(self, numbers: list[int], tier: int | None = None) -> list[int]:

        ints = (16, 17, 18, 27, 36, 45, 54, 63)
        if len(numbers) != 88 or any(type(x) is not int for x in numbers) or \
                any(not (0 <= x < (2**63 if i in ints else P_KB)) for i, x in enumerate(numbers)):
            raise PqError("opennew takes 88 values (D7: the two fold tags last)")
        return [int(x) for x in self._ask("opennew " + " ".join(map(str, self._tiered(numbers, tier))))]

    def note(self, payee8: list[int], amount: int, r8: list[int]) -> list[int]:

        if len(payee8) != 8 or len(r8) != 8 or any(not (0 <= x < P_KB) for x in payee8 + r8) or \
                type(amount) is not int or not (0 <= amount < 2**63):
            raise PqError("a note is payee 8, an amount in [0, 2**63) and a blinder 8")
        return [int(x) for x in self._ask("note " + " ".join(map(str, payee8 + [amount] + r8)))]

    def headdigest(self, numbers: list[int], tier: int | None = None) -> list[int]:

        if len(numbers) != 75 or any(not (0 <= x < P_KB) for x in numbers):
            raise PqError("a head's public parts are 75 field values (D7: the two fold tags last)")
        return [int(x) for x in self._ask("headdigest " + " ".join(map(str, self._tiered(numbers, tier))))]

    def accountkc(self, name8: list[int], kc8: list[int]) -> list[int]:

        return [int(x) for x in self._ask("accountkc " + " ".join(map(str, list(name8) + list(kc8))))]

    def keyc(self, key8: list[int]) -> list[int]:

        return [int(x) for x in self._ask("keyc " + " ".join(map(str, key8)))]

    def prove_async(self, numbers: list[int], tier: int | None = None) -> Future:
        f: Future = Future()

        def run():
            try:
                f.set_result(self.prove(numbers, tier))
            except Exception as e:
                f.set_exception(e)
        threading.Thread(target=run, daemon=True).start()
        return f

    def check(self, statement: list[int], proof: bytes) -> bool:
        if len(statement) != 17:
            self.held.s = 0.0
            return False
        try:
            self._ask("check " + " ".join(map(str, statement)) + " " + proof.hex())
            return True
        except PqError:
            return False

    def close(self):
        try:
            self.p.stdin.write("quit\n")
            self.p.stdin.flush()
        except (BrokenPipeError, ValueError):
            pass
        self.p.wait(timeout=5)
