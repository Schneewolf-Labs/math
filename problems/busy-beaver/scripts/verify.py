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


def abstract_successors(machine, config):
    """One-neighbor abstraction, independently implemented with bit masks."""
    state, here, left, right, far_left, far_right = config
    result = []
    for symbol in (0, 1):
        if not here & (1 << symbol):
            continue
        write, direction, target = machine[2 * state + symbol]
        if target is None:
            return None
        if direction == -1:
            result.append((target, left, far_left, 1 << write,
                           far_left, far_right | right))
        else:
            result.append((target, right, 1 << write, far_right,
                           far_left | left, far_right))
    return result


ABSTRACT_INITIAL = (0, 1, 1, 1, 1, 1)


def abstract_certificate(machine):
    todo, seen = [ABSTRACT_INITIAL], set()
    for _ in range(64):
        if not todo:
            break
        config = todo.pop()
        if config in seen:
            continue
        seen.add(config)
        successors = abstract_successors(machine, config)
        if successors is None:
            return None
        todo.extend(reversed(successors))  # false branch first, as in Lean
    return seen


def check_certificate(machine, cert):
    if cert is None or ABSTRACT_INITIAL not in cert:
        return False
    for config in cert:
        successors = abstract_successors(machine, config)
        if successors is None or any(c not in cert for c in successors):
            return False
    return True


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
    sizes = Counter()
    for machine in product(actions, repeat=4):
        if simulate(machine, 6) is not None:
            continue
        cert = abstract_certificate(machine)
        assert check_certificate(machine, cert), machine
        sizes[len(cert)] += 1
    assert sum(sizes.values()) == counts[None] == 10952
    print("Decider coverage: halting=9784, abstract invariant=10952, unknown=0")
    print("Abstract certificate sizes:", sorted(sizes.items()))
    # Negative controls: an actual halter and an incomplete closed-set claim.
    assert not check_certificate(parse(CHAMPIONS[0][0]),
                                 abstract_certificate(parse(CHAMPIONS[0][0])))
    assert not check_certificate(((1, 1, 0),) * 4, {ABSTRACT_INITIAL})
    print("Negative controls: halter and incomplete certificate rejected")


if __name__ == "__main__":
    main()
