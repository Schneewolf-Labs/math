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


# Phase 2: no symmetry reduction, and all four halting actions are retained.
ACTIONS3 = tuple(product((0, 1), (-1, 1), (None, 0, 1, 2)))


def partial_run(machine, bound=21):
    """Stop at a defined halt, the first missing instruction, or the budget."""
    state, head, tape = 0, 0, set()
    for elapsed in range(bound + 1):
        if state is None:
            return "halt", elapsed
        if elapsed == bound:
            return "timeout", elapsed
        index = 2 * state + (head in tape)
        action = machine[index]
        if action is None:
            return "query", index
        write, direction, state = action
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += direction
    raise AssertionError("unreachable")


def history_write(state, symbol, write):
    """Encode (bit, most recent state/read pair, previous state/read pair).

    A nonblank symbol has h = recent + 6*older and code = 2*h + bit;
    recent is in 1..6, older in 0..6. Blank has code zero.
    """
    old_h = symbol // 2
    older = (old_h - 1) % 6 + 1 if old_h else 0
    recent = 2 * state + symbol % 2 + 1
    return 2 * (recent + 6 * older) + write


def ngram_certificate(machine, limit=10000):
    """Untrusted fixed-point search with length-3, nearest-first n-grams."""
    zero = (0, 0, 0)
    left, right = {zero}, {zero}
    configs = {(0, 0, zero, zero)}
    while True:
        old_sizes = len(left), len(right), len(configs)
        for state, symbol, ls, rs in list(configs):
            write, direction, target = machine[2 * state + symbol % 2]
            if target is None:
                return None
            written = history_write(state, symbol, write)
            if direction == 1:
                left.add(ls)
                for new_right in right:
                    if rs[1:] == new_right[:-1]:
                        configs.add((target, rs[0], (written,) + ls[:-1], new_right))
            else:
                right.add(rs)
                for new_left in left:
                    if ls[1:] == new_left[:-1]:
                        configs.add((target, ls[0], new_left, (written,) + rs[:-1]))
            if len(configs) > limit:
                return None
        if old_sizes == (len(left), len(right), len(configs)):
            return left, right, configs


def check_ngram_certificate(machine, certificate):
    """Check initial membership and every local overlap, without trusting search."""
    if certificate is None:
        return False
    left, right, configs = certificate
    zero = (0, 0, 0)
    if zero not in left or zero not in right or (0, 0, zero, zero) not in configs:
        return False
    for state, symbol, ls, rs in configs:
        write, direction, target = machine[2 * state + symbol % 2]
        if target is None:
            return False
        written = history_write(state, symbol, write)
        if direction == -1:
            if rs not in right:
                return False
            for new_left in left:
                if ls[1:] == new_left[:-1]:
                    successor = target, ls[0], new_left, (written,) + rs[:-1]
                    if successor not in configs:
                        return False
        else:
            if ls not in left:
                return False
            for new_right in right:
                if rs[1:] == new_right[:-1]:
                    successor = target, rs[0], (written,) + ls[:-1], new_right
                    if successor not in configs:
                        return False
    return True


def partial_key(machine):
    key = 0
    for action in reversed(machine):
        if action is None:
            digit = 0
        else:
            write, direction, target = action
            digit = 1 + (write * 2 + (direction == 1)) * 4
            digit += 0 if target is None else target + 1
        key = 17 * key + digit
    return key


def machine_string(machine):
    entries = ["---" if a is None else
               str(a[0]) + ("L" if a[1] == -1 else "R") +
               ("Z" if a[2] is None else chr(65 + a[2])) for a in machine]
    return "_".join("".join(entries[i:i+2]) for i in range(0, len(entries), 2))


def verify_bb3():
    counts, weights, halting_times, weighted_times, sizes = (Counter() for _ in range(5))
    certificates, unknown = [], []
    branches = 0

    def visit(partial):
        nonlocal branches
        # Match Lean's first decider: a complete table with no halt targets.
        if all(a is not None and a[2] is not None for a in partial):
            counts["all_live"] += 1
            weights["all_live"] += 1
            return
        verdict, detail = partial_run(partial)
        if verdict == "query":
            branches += 1
            for action in ACTIONS3:
                child = partial.copy()
                assert child[detail] is None
                child[detail] = action
                visit(child)
            return
        weight = 16 ** partial.count(None)
        if verdict == "halt":
            halting_times[detail] += 1
            weighted_times[detail] += weight
        else:
            total = tuple(a if a is not None else (0, -1, None) for a in partial)
            abstract = abstract_certificate(total)
            if check_certificate(total, abstract):
                verdict = "abstract"
            else:
                cert = ngram_certificate(total)
                if check_ngram_certificate(total, cert):
                    verdict = "ngram"
                    certificates.append((partial_key(partial), cert))
                    sizes[len(cert[2])] += 1
                else:
                    verdict = "unknown"
                    unknown.append(machine_string(partial))
        counts[verdict] += 1
        weights[verdict] += weight

    visit([None] * 6)
    print("BB3 TNF leaf counts:", dict(sorted(counts.items())))
    print("BB3 represented total machines:", dict(sorted(weights.items())))
    print("BB3 halting times (leaves):", sorted(halting_times.items()))
    print("BB3 halting times (total machines):", sorted(weighted_times.items()))
    print("BB3 branch nodes:", branches, "; leaves:", sum(counts.values()))
    print("BB3 history 3-gram certificate sizes:", sorted(sizes.items()))
    for machine in unknown:
        print("UNKNOWN", machine)
    assert not unknown, "unresolved TNF leaves (listed above)"
    assert counts == {"all_live": 63360, "halt": 28340, "abstract": 12944, "ngram": 1632}
    assert weights == {"all_live": 63360, "halt": 7571840,
                       "abstract": 9109184, "ngram": 32832}
    assert sum(weights.values()) == 16 ** 6 == 16777216
    assert max(halting_times) == 21 and halting_times[21] == 16
    assert branches == 7085 and sum(counts.values()) == 106276
    # The independent checker must reject false initial/closure claims.
    zero = (0, 0, 0)
    singleton_cert = ({zero}, {zero}, {(0, 0, zero, zero)})
    assert not check_ngram_certificate(parse(CHAMPIONS[1][0]), singleton_cert)
    assert not check_ngram_certificate(((1, 1, 0),) * 6, singleton_cert)
    assert not check_ngram_certificate(((0, 1, 0),) * 6, (set(), {zero}, {(0, 0, zero, zero)}))
    print("BB3 negative controls: halter, incomplete closure, missing blank rejected")
    return certificates


def generate_certificates(certificates):
    """Deterministic Lean data generation. Every datum is kernel-checked later."""
    from pathlib import Path
    symbols = {0: (False, 0, 0)}

    def symbol(code):
        if code not in symbols:
            h = code // 2
            symbols[code] = bool(code % 2), (h - 1) % 6 + 1, (h - 1) // 6
        return "s" + str(code)

    def gram(values):
        return "(" + ",".join(symbol(code) for code in values) + ")"

    def certificate_text(cert):
        left, right, configs = cert
        locals_text = ",\n".join(
            "⟨" + str(q) + "," + symbol(b) + "," + gram(ls) + "," + gram(rs) + "⟩"
            for q, b, ls, rs in sorted(configs))
        return ("⟨[" + ",".join(gram(g) for g in sorted(left)) + "],[" +
                ",".join(gram(g) for g in sorted(right)) + "],[\n" + locals_text + "]⟩")

    texts = [certificate_text(cert) for _, cert in certificates]
    entries = sorted((key, index) for index, (key, _) in enumerate(certificates))
    assert len({key for key, _ in entries}) == len(entries)

    def tree(items):
        if not items:
            return ".empty"
        mid = len(items) // 2
        key, index = items[mid]
        return (f"(.node {key} cert{index} " + tree(items[:mid]) + " " + tree(items[mid+1:]) + ")")

    lines = ["import SchneewolfMath.BusyBeaver.NGram\n\n",
             "set_option maxRecDepth 10000\nset_option maxHeartbeats 0\n",
             "namespace SchneewolfMath.BusyBeaver\n\n",
             "-- Generated by problems/busy-beaver/scripts/verify.py --generate-certificates.\n",
             "-- Untrusted certificate data, checked by checkNGram in the final kernel proof.\n"]
    for code, (bit, recent, older) in sorted(symbols.items()):
        lines.append(f"private noncomputable def s{code} : HistorySymbol := ⟨{str(bit).lower()}, {recent}, {older}⟩\n")
    for index, cert in enumerate(texts):
        lines.append(f"private noncomputable def cert{index} : NGramCertificate 3 := {cert}\n\n")
    lines.extend(["noncomputable def bb3Certificates : CertificateDB :=\n", tree(entries),
                  "\n\nend SchneewolfMath.BusyBeaver\n"])
    path = Path(__file__).resolve().parents[3] / "SchneewolfMath/BusyBeaver/BB3Certificates.lean"
    text = "".join(lines)
    if path.exists() and path.read_text() == text:
        print("Certificates reproduce byte-for-byte:", path)
    else:
        path.write_text(text)
        print("Generated", len(entries), "certificates:", path)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate-certificates", action="store_true",
                        help="regenerate the untrusted BB3 Lean certificate data")
    args = parser.parse_args()
    main()
    certificates = verify_bb3()
    if args.generate_certificates:
        generate_certificates(certificates)
