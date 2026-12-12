# C1 / C2: WOWII conjecture 399c is false

**Status:** C1 `lean-verified` (2026-12-10), with the caveat that the Lean file is checked against Mathlib outside this repo's CI. C2 `informal`.
**Novelty:** no earlier refutation found (searches of 2026-12-10 and 2026-12-12). Not a priority claim.

## Statement

Register wording (status open on 2026-12-10): *If G is a connected graph on n > 2 vertices, then γ₂ ≤ (2/3)·WP(G) + 2|M|, where M is the set of vertices of minimum local independence.*

- γ₂: 2-domination number, the least size of a set D such that every vertex outside D has at least two neighbours in D.
- WP(G): the largest k with k + d_k ≤ n, for the degree sequence d₁ ≤ … ≤ d_n.
- Local independence of v: the independence number of the graph induced on the neighbours of v.

## Intuition

WP counts, roughly, how many low-degree vertices there are, and γ₂ ≤ WP + 1 is a theorem (DeLaViña and Pepper, 2012). The conjecture pays only two thirds of WP and makes up the difference with 2|M|. But |M| can be 1: a pendant vertex has a single neighbour, so its local independence is 1, and if no other vertex has a clique neighbourhood it is alone in M. Then the bound is (2/3)·WP + 2, and it breaks as soon as γ₂ is close to WP and WP is large enough.

## C1: the smallest counterexamples

Exhaustive search: no counterexample on n ≤ 10, exactly two on n = 11.

| graph6 | edges | sorted degrees | WP | M | γ₂ | bound |
|---|---|---|---|---|---|---|
| `J?bMT]nneZ_` | 31 | 1,3,3,6,7,7,7,7,7,7,7 | 4 | {3} | 5 | 14/3 |
| `J?AAD?c{Ds?` | 15 | 1,2,2,2,2,2,2,4,4,4,5 | 7 | {4} | 7 | 20/3 |

Checks: C checker (from the Lean statement), `scripts/check399c.py` (from the register wording), and Lean.

**Lean.** `lean/Wowii399c.lean` proves the negation of the formal-conjectures statement for the first graph. The statement body and the four definitions it uses are copied verbatim from formal-conjectures @ `e45e048`, with no deviations. `lean/check.sh` reports axioms `[propext, Classical.choice, Quot.sound]`; there is no `native_decide`. Caveats: compiled against Mathlib (Lean v4.35.0) of a separate project, not inside formal-conjectures and not in this repo's CI; it quantifies over `α : Type`.

## C2: an infinite family

H_k: take k pairs {x_i, y_i}; join every two of these 2k vertices except x_i with y_i (a cocktail-party graph); add u_i adjacent to x_i and y_i; add one pendant p adjacent to x₀. So n = 3k + 1.

- Degrees: p has 1, each u_i has 2, the rest have 2k − 1 or 2k. Hence WP = k + 2.
- Local independence: 1 at p, 2 at u_i, at least 3 elsewhere. Hence M = {p} for k ≥ 2.
- γ₂ = k + 2. Lower bound: p must be in D or have two neighbours in D, and it has one, so p ∈ D. Each triple {u_i, x_i, y_i} needs u_i ∈ D or both x_i, y_i ∈ D, so at least one vertex per triple. If D had exactly one vertex per triple besides p, it would be all the u_i, and then x_j for j ≥ 1 would have only u_j in D. Upper bound: {p, x₀, y₀, u₁, …, u_{k−1}}.
- So the conjecture fails iff k + 2 > (2/3)(k + 2) + 2, that is k ≥ 5 (16 vertices), and the gap (k + 2)/3 − 2 grows without bound.

`scripts/family399c.py` prints H_k in graph6; `scripts/check399c.py` confirms WP = γ₂ = k + 2 and M = {p} for k = 2, …, 6. The general argument above is a hand proof, not machine-checked.
