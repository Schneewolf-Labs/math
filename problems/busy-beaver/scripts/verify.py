#!/usr/bin/env python3
"""Independent plain-tape simulator; a computation, not a proof."""
from collections import Counter
from itertools import product

CHAMPIONS = [
    ("1RB1LB_1LA1RZ", 6),
    ("1RB1RZ_1LB0RC_1LC1LA", 21),
    ("1RB1LB_1LA0LC_1RZ1LD_1RD0RA", 107),
]


def parse(text):
    rows = text.split("_")
    result = []
    for row in rows:
        assert len(row) == 6
        for i in (0, 3):
            w, d, q = row[i:i + 3]
            assert w in "01" and d in "LR"
            target = None if q == "Z" else ord(q) - ord("A")
            assert target is None or 0 <= target < len(rows)
            result.append((int(w), -1 if d == "L" else 1, target))
    return tuple(result)


def simulate(machine, fuel):
    state, head, tape = 0, 0, set()
    for count in range(1, fuel + 1):
        write, direction, target = machine[2 * state + (head in tape)]
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += direction
        state = target
        if state is None:
            return count
    return None


def main():
    for text, expected in CHAMPIONS:
        actual = simulate(parse(text), expected + 1)
        assert actual == expected, (text, actual, expected)
        print(f"{text}: {actual} steps (including final write/move/halt)")
    actions = tuple(product((0, 1), (-1, 1), (None, 0, 1)))
    counts = Counter(simulate(m, 6) for m in product(actions, repeat=4))
    assert sum(counts.values()) == 12 ** 4 == 20736
    assert counts[6] > 0
    print("Machine representation: 12 actions per entry, 12^4 = 20736 machines")
    print("Halting times through 6:", sorted((k, v) for k, v in counts.items() if k))
    print("Not halted within 6 (not a nonhalting proof):", counts[None])


if __name__ == "__main__":
    main()
