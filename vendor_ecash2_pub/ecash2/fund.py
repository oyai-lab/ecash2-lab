from __future__ import annotations

import hashlib
import json

GENESIS = b"\x00" * 32
PAY_KINDS = ("whole", "bounty")

def _canon(entry: dict) -> bytes:
    return json.dumps(entry, sort_keys=True, separators=(",", ":")).encode()

def link(prev: bytes, entry: dict) -> bytes:

    return hashlib.sha256(b"ecash2/fund/v1" + prev + _canon(entry)).digest()

def _int(x) -> bool:
    return type(x) is int

class WithdrawalFund:

    def __init__(self, seed: int):
        if not _int(seed) or seed < 0:
            raise ValueError("fund seed is a whole number of units, 0 or more")
        self.balance = 0
        self.record: list[dict] = []
        self._head = GENESIS
        self._credited: set[int] = set()
        self._drawn: set[str] = set()
        self._add({"kind": "seed", "amount": seed})

    def _add(self, entry: dict) -> dict:
        amt = entry["amount"]
        self.balance += amt if entry["kind"] in ("seed", "credit") else -amt
        line = dict(entry, prev=self._head.hex(), balance=self.balance)
        self.record.append(line)
        self._head = link(self._head, line)
        return line

    def head(self) -> bytes:
        return self._head

    def credit(self, epoch: int, amount: int) -> dict:

        if not _int(epoch) or epoch < 0:
            raise ValueError("epoch is a whole number, 0 or more")
        if not _int(amount) or amount < 0:
            raise ValueError("a credit is a whole number of units, 0 or more")
        if epoch in self._credited:
            raise ValueError(f"fund: epoch {epoch} already credited")
        self._credited.add(epoch)
        return self._add({"kind": "credit", "epoch": epoch, "amount": amount})

    def draw(self, ref: str, owed: int, held: int) -> dict:

        if not isinstance(ref, str) or not ref:
            raise ValueError("a withdrawal names its ref")
        if not _int(owed) or not _int(held) or owed < 0 or held < 0:
            raise ValueError("owed and held are whole numbers of units, 0 or more")
        if ref in self._drawn:
            raise ValueError(f"fund: withdrawal {ref} already drawn on")
        from_reserve = min(owed, held)
        short = owed - from_reserve
        if short == 0:
            return {"from_reserve": from_reserve, "from_fund": 0, "unpaid": 0, "line": None}
        pay = min(short, self.balance)
        self._drawn.add(ref)
        line = self._add({"kind": "draw", "ref": ref, "owed": owed, "held": held, "amount": pay,
                          "unpaid": short - pay})
        return {"from_reserve": from_reserve, "from_fund": pay, "unpaid": short - pay, "line": line}

    def pay(self, kind: str, ref: str, owed: int) -> dict:

        if kind not in PAY_KINDS:
            raise ValueError(f"fund: kind {kind!r} is not a payout")
        if not isinstance(ref, str) or not ref:
            raise ValueError("a payout names its ref")
        if not _int(owed) or owed <= 0:
            raise ValueError("owed is a whole number of units, 1 or more")
        done = self.__dict__.setdefault("_paid", set())
        if (kind, ref) in done:
            raise ValueError(f"fund: {kind} {ref} already paid")
        done.add((kind, ref))
        pay = min(owed, self.balance)
        line = self._add({"kind": kind, "ref": ref, "owed": owed, "amount": pay, "unpaid": owed - pay})
        return {"paid": pay, "unpaid": owed - pay, "line": line}

def check(record: list, seed: "int | None" = None) -> "str | None":

    if not isinstance(record, list) or not record:
        return "empty record"
    prev, bal = GENESIS, 0
    credited, drawn, paid = set(), set(), set()
    for i, line in enumerate(record):
        if not isinstance(line, dict):
            return f"line {i}: not a line"
        k, amt = line.get("kind"), line.get("amount")
        if line.get("prev") != prev.hex():
            return f"line {i}: does not link to the line before"
        if not _int(amt) or amt < 0:
            return f"line {i}: amount"
        if (i == 0) != (k == "seed"):
            return f"line {i}: the seed is the first line and only the first"
        if k == "seed":
            if set(line) != {"kind", "amount", "prev", "balance"}:
                return f"line {i}: fields"
            if seed is not None and amt != seed:
                return f"line {i}: seed {amt}, expected {seed}"
            bal += amt
        elif k == "credit":
            e = line.get("epoch")
            if set(line) != {"kind", "epoch", "amount", "prev", "balance"} or not _int(e) or e < 0:
                return f"line {i}: fields"
            if e in credited:
                return f"line {i}: epoch {e} credited twice"
            credited.add(e)
            bal += amt
        elif k == "draw":
            ref, owed, held, unpaid = line.get("ref"), line.get("owed"), line.get("held"), line.get("unpaid")
            if set(line) != {"kind", "ref", "owed", "held", "amount", "unpaid", "prev", "balance"} or \
                    not isinstance(ref, str) or not all(_int(x) and x >= 0 for x in (owed, held, unpaid)):
                return f"line {i}: fields"
            if ref in drawn:
                return f"line {i}: withdrawal {ref} drawn twice"
            drawn.add(ref)
            short = owed - min(owed, held)
            if short == 0:
                return f"line {i}: a draw on a withdrawal its reserve covers"
            if amt != min(short, bal) or unpaid != short - amt:
                return f"line {i}: draws {amt}, the shortfall is {short} and the fund held {bal}"
            bal -= amt
        elif k in PAY_KINDS:
            ref, owed, unpaid = line.get("ref"), line.get("owed"), line.get("unpaid")
            if set(line) != {"kind", "ref", "owed", "amount", "unpaid", "prev", "balance"} or \
                    not isinstance(ref, str) or not ref or not _int(owed) or owed <= 0 or not _int(unpaid):
                return f"line {i}: fields"
            if (k, ref) in paid:
                return f"line {i}: {k} {ref} paid twice"
            paid.add((k, ref))
            if amt != min(owed, bal) or unpaid != owed - amt:
                return f"line {i}: pays {amt}, owed {owed} and the fund held {bal}"
            bal -= amt
        else:
            return f"line {i}: kind {k!r}"
        if line.get("balance") != bal:
            return f"line {i}: balance {line.get('balance')}, rechecked {bal}"
        prev = link(prev, line)
    return None
