#!/usr/bin/env python3
"""Independent cross-check for the Lean BusyBeaver development.

* Simulates the bbchallenge champions (step count includes the halting step).
* Enumerates all 2-state machines in the Lean normalization (9^4 = 6561: each
  transition is 1RZ or one of 8 non-halting actions) and histograms halting
  times within a large step limit; reports the max (expected 6).
"""
from collections import Counter
from itertools import product


def parse(s):
    """bbchallenge string -> {(state, sym): (write, move, next or None)}."""
    tm = {}
    for q, row in enumerate(s.split("_")):
        for sym in (0, 1):
            t = row[3 * sym:3 * sym + 3]
            if t == "---":
                continue
            nxt = None if t[2] == "Z" else ord(t[2]) - ord("A")
            tm[(q, sym)] = (int(t[0]), 1 if t[1] == "R" else -1, nxt)
    return tm


def run(tm, limit):
    """Steps until halting (halting transition counted), or None."""
    tape, pos, q = {}, 0, 0
    for k in range(1, limit + 1):
        w, mv, nxt = tm.get((q, tape.get(pos, 0)), (1, 1, None))
        tape[pos] = w
        pos += mv
        if nxt is None:
            return k
        q = nxt
    return None


def main():
    champs = {"1RB1LB_1LA1RZ": 6, "1RB1RZ_1LB0RC_1LC1LA": 21,
              "1RB1LB_1LA0LC_1RZ1LD_1RD0RA": 107}
    for s, want in champs.items():
        got = run(parse(s), 10_000)
        print(f"{s}: {got} steps (expected {want})")
        assert got == want
    acts = [(1, 1, None)] + [(w, m, q) for w in (0, 1) for m in (-1, 1) for q in (0, 1)]
    hist = Counter()
    for t in product(acts, repeat=4):
        tm = {(0, 0): t[0], (0, 1): t[1], (1, 0): t[2], (1, 1): t[3]}
        hist[run(tm, 1000)] += 1
    total = sum(hist.values())
    print(f"machines: {total}")
    for k in sorted(hist, key=lambda x: (x is None, x or 0)):
        print(f"  halts at {k}: {hist[k]}" if k else f"  no halt within 1000: {hist[k]}")
    mx = max(k for k in hist if k)
    print(f"max halting time: {mx}")
    assert total == 6561 and mx == 6


if __name__ == "__main__":
    main()
