#!/usr/bin/env python3
"""Explicit inductive invariants for the two BB(4) REPWL holdouts.

M1 = 1RB0RB_1LC1RB_---0LD_1RA1LD   (halting entry: C reading 0)
M2 = 1RB1LA_1LA0RC_1LD1RC_---0LA   (halting entry: D reading 0)

Notation: `1^k [X0] 1^m 0 1^j` is a tape that is blank (0) outside the
displayed cells, head on the displayed `0` cell in state X.

M1 family F1(k, m, j):  1^k [D0] 1^m 0 1^j  with m even, k + j odd.
  m >= 2 : F1(k, m, j)   -> F1(k+1, m-2, j+1)   in 2m+1 steps
  m == 0 : F1(k, 0, j)   -> F1(0, k+j+1, 1)     in k+2j+5 steps
  start  : blank [A0]    -> F1(0, 0, 1)         in 3 steps
  (m == 1 would halt: 1^k [D0] 1 0 1^j reaches C reading 0.)

M2 family F2(k, m):  1^k [A0] 1^m 0 1^k  with m even.
  m >= 2 : F2(k, m)      -> F2(k+1, m-2)        in 2m+1 steps
  m == 0 : F2(k, 0)      -> F2(0, 2k+2)         in k+3 steps
  start  : blank [A0]  =  F2(0, 0)
  (m == 1 would halt: 1^k [A0] 1 0 1^j reaches D reading 0.)

Head positions: a sweep moves the bracketed cell one to the right; a
turnaround moves it to the blank cell just left of the leading 1^k block
(position p - k - 1).  Lean: SchneewolfMath/BusyBeaver/BB4Hard.lean.

The script checks every predicted macro transition against direct
simulation (full tape comparison) for many millions of steps.
"""
import sys

M1 = "1RB0RB_1LC1RB_---0LD_1RA1LD"
M2 = "1RB1LA_1LA0RC_1LD1RC_---0LA"


def parse(s):
    table = {}
    for q, part in enumerate(s.split("_")):
        for r in range(2):
            t = part[3 * r:3 * r + 3]
            table[(q, r)] = None if t == "---" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return table


class TM:
    def __init__(self, s):
        self.t = parse(s)
        self.tape = set()  # positions holding 1
        self.h = 0
        self.q = 0
        self.steps = 0

    def step(self):
        sym = 1 if self.h in self.tape else 0
        a = self.t[(self.q, sym)]
        if a is None:
            raise RuntimeError(f"halting entry read at step {self.steps}: state {'ABCD'[self.q]} symbol {sym}")
        w, d, q = a
        if w:
            self.tape.add(self.h)
        else:
            self.tape.discard(self.h)
        self.h += d
        self.q = q
        self.steps += 1


def ones(lo, n):
    return set(range(lo, lo + n))


def f1_tape(k, m, j, p):
    return ones(p - k, k) | ones(p + 1, m) | ones(p + m + 2, j)


def f2_tape(k, m, p):
    return ones(p - k, k) | ones(p + 1, m) | ones(p + m + 2, k)


def check(tm, q, tape, p):
    assert tm.q == q and tm.h == p and tm.tape == tape, (tm.steps, tm.q, tm.h)


def verify_m1(max_steps):
    tm = TM(M1)
    for _ in range(3):
        tm.step()
    k, m, j, p = 0, 0, 1, tm.h
    check(tm, 3, f1_tape(k, m, j, p), p)
    macro = 0
    while tm.steps < max_steps:
        assert m % 2 == 0 and (k + j) % 2 == 1
        if m >= 2:
            n, (k, m, j, p) = 2 * m + 1, (k + 1, m - 2, j + 1, p + 1)
        else:
            n, (k, m, j, p) = k + 2 * j + 5, (0, k + j + 1, 1, p - k - 1)
        for _ in range(n):
            tm.step()
        check(tm, 3, f1_tape(k, m, j, p), p)
        macro += 1
    return tm.steps, macro, (k, m, j)


def verify_m2(max_steps):
    tm = TM(M2)
    k, m, p = 0, 0, 0
    check(tm, 0, f2_tape(k, m, p), p)
    macro = 0
    while tm.steps < max_steps:
        assert m % 2 == 0
        if m >= 2:
            n, (k, m, p) = 2 * m + 1, (k + 1, m - 2, p + 1)
        else:
            n, (k, m, p) = k + 3, (0, 2 * k + 2, p - k - 1)
        for _ in range(n):
            tm.step()
        check(tm, 0, f2_tape(k, m, p), p)
        macro += 1
    return tm.steps, macro, (k, m)


def verify_halting_cases():
    """m odd = 1 really does halt; confirms the parity constraint is needed."""
    for s, q, tape in ((M1, 3, f1_tape(2, 1, 3, 0)), (M2, 0, f2_tape(2, 1, 0))):
        tm = TM(s)
        tm.q, tm.h, tm.tape = q, 0, set(tape)
        try:
            for _ in range(100):
                tm.step()
        except RuntimeError:
            continue
        raise AssertionError("expected halt for m = 1")


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5_000_000
    verify_halting_cases()
    print("M1", verify_m1(n))
    print("M2", verify_m2(n))
    print("OK")
