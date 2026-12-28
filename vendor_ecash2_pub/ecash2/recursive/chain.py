import os
import subprocess
import threading
from concurrent.futures import Future

from .pq import P_KB, BANKNOTE_CAP, PqError, _payment_ok

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "native", "target", "release", "chainstep")

HBIN = os.path.join(HERE, "native", "target", "release", "hchainstep")

class ChainProof:

    __slots__ = ("stage", "statement", "proof")

    def __init__(self, stage, statement, proof):
        self.stage, self.statement, self.proof = stage, statement, proof

class ChainStep:
    def __init__(self, cap: int = BANKNOTE_CAP, queries: int | None = None, binary: str = BIN,
                 pinned: str | None = None, pin_out: str | None = None):

        args = [binary, str(cap)] + ([str(queries)] if queries else []) + (["--pinned", pinned] if pinned else [])
        env = dict(os.environ, ECASH2_CHAIN_PIN_OUT=pin_out) if pin_out else None
        self.p = subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, env=env)
        self.lock = threading.Lock()

    def _ask(self, line: str) -> list[str]:
        with self.lock:
            self.p.stdin.write(line + "\n")
            self.p.stdin.flush()
            out = self.p.stdout.readline()
        if not out:
            raise PqError("chainstep closed")
        parts = out.split()
        if parts[0] != "ok":
            raise PqError(out.strip())
        return parts[1:]

    def verifiers(self) -> list[bytes]:
        r = self._ask("verifiers")
        n = int(r[0])
        return [bytes.fromhex(x) for x in r[1:1 + n]]

    @staticmethod
    def _proof(r: list[str]) -> ChainProof:
        stage = int(r[0])
        n = int(r[1])
        return ChainProof(None if stage < 0 else stage, [int(x) for x in r[2:2 + n]], bytes.fromhex(r[2 + n]))

    def _handle(self, h: str) -> str:
        if not h or any(c.isspace() for c in h):
            raise PqError("a handle is one word")
        return h

    def open(self, h: str, numbers: list[int]) -> ChainProof:

        _payment_ok(numbers)
        return self._proof(self._ask(f"open {self._handle(h)} " + " ".join(map(str, numbers))))

    def next(self, h: str, numbers: list[int]) -> ChainProof:

        _payment_ok(numbers)
        return self._proof(self._ask(f"next {self._handle(h)} " + " ".join(map(str, numbers))))

    def next_async(self, h: str, numbers: list[int]) -> Future:

        f: Future = Future()

        def run():
            try:
                f.set_result(self.next(h, numbers))
            except BaseException as e:
                f.set_exception(e)
        threading.Thread(target=run, daemon=True).start()
        return f

    def check(self, c: ChainProof, seed8: list[int], end8: list[int], count: int) -> None:

        for v in (seed8, end8):
            if len(v) != 8 or any(type(x) is not int or not 0 <= x < P_KB for x in v):
                raise PqError("seed and end are 8 field values")
        if type(count) is not int or not 0 < count < 2**63:
            raise PqError("a count is a positive integer")
        if any(type(x) is not int or not 0 <= x < P_KB for x in c.statement):
            raise PqError("a statement is field values")
        stage = -1 if c.stage is None else int(c.stage)
        self._ask(f"check {stage} {count} " + " ".join(map(str, seed8 + end8)) +
                  f" {len(c.statement)} " + " ".join(map(str, c.statement)) + " " + c.proof.hex())

    def pay(self, numbers: list[int]) -> list[int]:

        _payment_ok(numbers)
        return [int(x) for x in self._ask("pay " + " ".join(map(str, numbers)))]

    def drop(self, h: str) -> None:
        self._ask(f"drop {self._handle(h)}")

    def save(self, h: str) -> tuple:

        r = self._ask(f"save {self._handle(h)}")
        stage, n = int(r[0]), int(r[1])
        return (None if stage < 0 else stage, [int(x) for x in r[2:2 + n]], bytes.fromhex(r[2 + n]))

    def load(self, h: str, saved: tuple, seed8: list[int], end8: list[int], count: int) -> None:

        stage, statement, b = saved
        for v in (seed8, end8):
            if len(v) != 8 or any(type(x) is not int or not 0 <= x < P_KB for x in v):
                raise PqError("seed and end are 8 field values")
        if type(count) is not int or not 0 < count < 2**63:
            raise PqError("a count is a positive integer")
        if any(type(x) is not int or not 0 <= x < P_KB for x in statement):
            raise PqError("a statement is field values")
        st = -1 if stage is None else int(stage)
        self._ask(f"load {self._handle(h)} {st} {count} " + " ".join(map(str, list(seed8) + list(end8))) +
                  f" {len(statement)} " + " ".join(map(str, statement)) + " " + bytes(b).hex())

    def close(self) -> None:
        try:
            self.p.stdin.write("quit\n")
            self.p.stdin.flush()
        except (BrokenPipeError, ValueError):
            pass
        self.p.wait(timeout=10)
