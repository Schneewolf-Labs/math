# Problem: Written on the Wall II (Graffiti.pc), small-graph falsification

- **Status (2026-12-12):** 13 open conjectures checked on every connected graph with at most 11 vertices. Conjecture 399c is refuted (`lean-verified` counterexample, see caveat below). Conjecture 402 is refuted too, but that was already known. The other targets have no counterexample on ≤ 11 vertices (`tested`, not proved).
- **Origin:** E. DeLaViña, *Written on the Wall II, Conjectures of Graffiti.pc* ([register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)). Formal statements: [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/WrittenOnTheWallII/`, commit `e45e048` (2026-12-10).
- **Lean:** [`lean/Wowii399c.lean`](lean/Wowii399c.lean). It needs Mathlib, so it is **not** part of this repo's `SchneewolfMath` build or CI; see [How to run](#how-to-run).

## The problem in plain words

Graffiti.pc is a program that guesses inequalities between graph invariants, such as "the 2-domination number is at most this expression in the degrees". DeLaViña's list has several hundred of them, many still open. Each one is a finite check on any given graph, so the first thing to do is try every small graph.

We took 13 conjectures that formal-conjectures tagged `research open` with no recorded pending solution: 84, 180, 190, 199, 298, 384b, 389a (and its floor and ceil rounding variants), 392f, 399c, 402, 418b, 434d, 434e.

**Method.** Enumerate connected graphs with nauty `geng`, compute every invariant by brute force, and evaluate each conjecture exactly as its Lean statement reads. Two implementations were written independently from the Lean statements, a fast C program and a literal Python reference, and compared field by field: 0 differences on all 12,111 connected graphs with 3 ≤ n ≤ 8.

## Claim Family Summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | WOWII 399c, γ₂ ≤ (2/3)·WP + 2\|M\|, is false: an 11-vertex counterexample | `lean-verified` (against Mathlib, outside this repo's CI) | [`claims/c1-conj399c.md`](claims/c1-conj399c.md) |
| C2 | 399c fails on an infinite family H_k (3k+1 vertices, k ≥ 5), with unbounded gap | `informal` (+ brute force for k ≤ 6) | [`claims/c1-conj399c.md`](claims/c1-conj399c.md) |
| C3 | WOWII 402 is false on 11 vertices (555 graphs) | `tested`; **known**, evanmroche/graffiti-lean, 2026-12-08 | [`claims/c3-sweep.md`](claims/c3-sweep.md) |
| C4 | 84, 180, 190, 199, 298, 384b, 392f, 418b, 434d, 434e hold on all connected graphs with n ≤ 11 | `tested` | [`claims/c3-sweep.md`](claims/c3-sweep.md) |

## What is and is not claimed

- 399c: we searched GitHub code, the formal-conjectures pull requests and issues, the web, and the result collections we know of on 2026-12-10 and again on 2026-12-12, and found no earlier refutation. The register lists it as open. That is "not found", **not a priority claim**. Many groups are working through this list.
- C4 is evidence, not proof. Several of these have since been proved by others (84, 434d, 434e); see `NOTES.md`.
- A counterexample to a Lean statement refutes DeLaViña's conjecture only if the formalization matches her wording. For 399c and 402 we re-checked the violating graphs with stand-alone scripts written from the register's own definitions (`scripts/check399c.py`, `scripts/check402.py`).
- The floor variant of 389a also fails at n = 11 (613 graphs), but that variant is a rounding choice made in formal-conjectures. The register does not say how to round n/4.

## How to run

```bash
# needs nauty's geng on PATH or GENG=/path/to/geng
make -C problems/wowii-graffiti/scripts                       # builds wowii_check
geng -cq 9 | problems/wowii-graffiti/scripts/wowii_check      # 261,080 graphs, ~2 s; violations on stdout, summary on stderr
python3 problems/wowii-graffiti/scripts/check399c.py < problems/wowii-graffiti/results/c399c_n11.txt
python3 problems/wowii-graffiti/scripts/family399c.py 5 6 | python3 problems/wowii-graffiti/scripts/check399c.py
```

The n = 11 sweep (1,006,700,565 graphs) took about 2 hours on 20 cores: `scripts/run_n11.sh`.

Lean: `lean/check.sh` compiles `lean/Wowii399c.lean` with the Mathlib of a separate local project (Lean v4.35.0) and checks the axioms. Set `MATHLIB_PROJECT=/path/to/project` to any Lake project with a built Mathlib (default `~/Projects/grh-corollaries`).

See [`NOTES.md`](NOTES.md) for the lab notebook, including dead ends and what others have already settled.
