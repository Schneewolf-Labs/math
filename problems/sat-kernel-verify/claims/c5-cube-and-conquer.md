# C5: Kernel-only cube-and-conquer composition

- **Status:** `lean-verified`, Mathlib-free, included in hosted CI.
- **Generic theorem:** `cubeAndConquer_sound` proves that if every
  `base ++ cubeClauses cube` is UNSAT and `negatedCubes cubes` is UNSAT, then
  `base` is UNSAT. Cubes are finite lists of literals interpreted conjunctively;
  the cover formula has one clause of negated literals per cube, with no base
  clauses. `negatedCubes_unsat_iff` proves that this is exactly coverage of every
  Boolean assignment. No consistency, disjointness, or nonemptiness is assumed.
  `cubeAndConquer_checkRup` supplies the certificate-level corollary using the
  existing proved checker.
- **Independent validation:** `vdw2_4_35_unsat_via_cubes` refutes
  `encodeVdW2_4 35` using all four sign combinations of variables 1 and 2.
  `vdw35Cubes_cnf_eq` checks the input bridge; `vdw35Cubes_unsat` composes the
  leaves and cover; `vdw2_4_upper_via_cubes` transfers this to every two-coloring.
  This import graph contains neither the old monolithic certificate nor its
  upper-bound theorem. It is a second proof of the already known upper bound.
- **Certificates:** CaDiCaL 2.1.3 emits 441, 298, 415, and 300 RUP additions
  for the four 376-clause leaves, and 3 additions for the four-clause cover.
  Every input equality and every checker acceptance uses kernel reduction.
  There is no trusted split combinator or trusted solver result.
- **Measured cost:** fresh cube data/check/assembly modules with warm common
  imports: 78.65 s wall with two compiler slots, maximum 3,071,140 KiB
  (2.93 GiB) per module. See [NOTES](../NOTES.md) and the retained receipts.
- **Scope:** this validates composition, not scalability to Schur S(4).
  The driver uses monolithic checking per leaf and is not a large-cube scheduler.
  All new headlines are in both axiom lists; their dependencies are restricted
  to `propext`, `Classical.choice`, and `Quot.sound`.
