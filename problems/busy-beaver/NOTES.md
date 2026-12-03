# Notes: busy-beaver

## 2026-12-03: BB(2) = 6 kernel-verified (Claude attempt, branch `bb-claude`)

### Files
- `Defs.lean` (trusted): `Dir`, `Trans`, `Machine`, `Config` (Int-indexed tape), `init`, `step`, `run`, `HaltsIn`. Contains no lemmas.
- `Abstract.lean`: abstract configurations `ACfg` = state, symbol under the head, the left and right cell lists (nearest first), and one flag per side ("everything beyond the list is blank" or "unknown"). `Abs a c` relates one to a concrete `Config`. The key lemma is `succs_sound`: every concrete step is matched by an abstract successor. The leaving side is truncated to `d` cells (`trunc`; the flag stays "blank" only if all dropped cells are 0). When the head enters an unknown cell, the step branches on 0 or 1.
- `Deciders.lean`:
  - `simHalt`: exact simulation that gives up if an abstract step ever branches. Sound by `simHalt_sound`.
  - `certNonHalt M d S`: `initA ∈ S`, and every element of `S` has a non-halting transition with all successors in `S`. Then M never halts (`certNonHalt_sound`, by induction over `run`). This one check covers both cyclers and translated cyclers: a translated cycler leaves its trail behind the truncated window and runs into "blank" territory.
  - `explore`: untrusted worklist search that produces `S`.
  - `decideBounded` combines the two and is sound by `decideBounded_sound`.
- `BB2.lean`: the champions for 2, 3 and 4 states (6, 21 and 107 steps), normalization, enumeration, `checkAll2_true`, and `bb2`.

### Gotchas
- `explore` written as a mutual `where` helper compiled to well-founded recursion, and kernel `decide` got stuck on it. The fix was two separate structurally recursive functions (`addNew`, `explore`).
- The axiom gate flagged compiler auxiliaries as "custom axioms": `init._elambda_1` from `fun _ => false`, and a `List.hasDecEq … _spec_1` from `deriving DecidableEq` on `ACfg`. The fixes were a named `blankTape` and a hand-written `eqL`/`ACfg.eqB`/`memA` with soundness lemmas.
- Window d = 1 already decides all 6561 machines. We use d = 2 and fuel 100 as margin.

### Numbers
- Gate: about 1m33s total. `champ4_simHalt` (107 steps) under `decide +kernel` is fast; `checkAll2_true` dominates.
- 6561 machines: 1165 halt (k = 1:729, 2:324, 3:72, 4:26, 5:4, 6:10) and 5396 are certified non-halting. Cross-checked by `scripts/simulate.py`.
