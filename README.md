# Schneewolf Labs math notebook

[![verify](https://github.com/Schneewolf-Labs/math/actions/workflows/verify.yml/badge.svg)](https://github.com/Schneewolf-Labs/math/actions/workflows/verify.yml)

**CI coverage:** GitHub-hosted CI verifies BB(2), BB(3), the SAT checker and
encodings, W(2,3), W(2,4), the W(3,3) lower bound, other small Lean results,
and the BB(4) infrastructure (including `tnf4_coverage` and both REPWL nonhalting
proofs). It does **not** compile the exhaustive BB(4) leaf proof or audit `bb4`.
It also excludes the W(3,3) upper bound and final assembly: the monolithic
attempt hit 28 GiB, and the result is checked offline using 132 RUP chunks
(2.29 GiB maximum per checking module).
The 601-module BB(4) build takes about 20 hours cold, beyond the hosted runner's
6-hour limit. BB(4) = 107 is kernel-verified offline on a large machine; see
[Reproduce / verify](#reproduce--verify) for the full gate and receipt.

This repo is Schneewolf Labs' open notebook for research on open problems and for formal verification in Lean 4 (v4.19.0, no Mathlib). The workflow is: **falsify computationally first, then formalize.** A claim is first attacked with small, deterministic scripts that look for counterexamples. Only claims that survive get a proof sketch and, if feasible, a Lean formalization. **Nothing counts as proved until the Lean kernel accepts it.**

## How this repo is made (AI disclosure)

The research, scripts and Lean proofs here are produced largely by **AI agents**: an operator agent named Vera supervises Claude and Codex code agents. Schneewolf Labs provides human direction.

What that means for you as a reader:

- Results tagged **`lean-verified`** have been checked by the Lean kernel (see [Reproduce / verify](#reproduce--verify)). You can re-check them yourself.
- Anything tagged **`tested`**, **`informal`** or **`conjectured`** is **not a proof**. These are computational evidence, proof sketches or open statements, and they may contain mistakes. Notes marked "from memory, not re-checked" are exactly that.

## Problem index

| Problem | What it is | Claims (status as written in the claim files) |
|---------|------------|-----------------------------------------------|
| [busy-beaver](problems/busy-beaver/README.md) | Maximum halting runtime of two-symbol Turing machines, counting the final halt instruction. Independent kernel-only replication (prior Lean BB(4): Fornet 2026; Coq-BB5). | C1 BB(2) = 6: `lean-verified` · C2 BB(3) = 21: `lean-verified` · C4 BB(4) = 107: `lean-verified` **offline; exhaustive proof excluded from hosted CI**; champion runtimes 6, 21, 107 `lean-verified` (C3 is the computational survey) |
| [cubic-prime-factors](problems/cubic-prime-factors/README.md) | Does n³ + n + 1 always have at most two distinct prime factors? No: n = 13 gives 2211 = 3 · 11 · 67. | C1 ω(f(n)) ≤ 2: `refuted` · C2 local divisibility by 2, 3, 5, 7, 9: `informal` · C3 ω(f(n)) is unbounded: `informal` · C4 root counts of x³+x+1 mod p: `tested` · C5 infinitely many n with f(n) prime / ω ≤ 2: `conjectured` |
| [ecdlp-index-calculus](problems/ecdlp-index-calculus/README.md) | Toy-curve lab on why elliptic-curve discrete log resists index calculus over prime fields. Defensive/debunking; toy curves only. | C1 Pollard rho scaling ≈ n^0.5: `tested` · C2 Semaev S3/S4 vanishing: `tested` · C3 m=2 index calculus ≈ n^{2/3}, loses to rho: `tested` · C4 sub-√n prime-field ECDLP algorithm: `conjectured` (famous open problem, not ours) · C5 fixed-m reduces to the point-decomposition wall; m alone buys nothing: `tested`+`informal` |
| [goldbach-odd-composite](problems/goldbach-odd-composite/README.md) | Goldbach's "other conjecture": every odd composite is p + 2k². False; 5777 and 5993 are the only counterexamples ≤ 10⁶. | *No `claims/` directory; status taken from its README/NOTES.* Computationally `refuted`. The 5777 counterexample is `lean-verified` in `SchneewolfMath/GoldbachOther.lean`. 5993 is not formalized. |
| [graceful-trees](problems/graceful-trees/README.md) | Graceful Tree Conjecture (Ringel–Kotzig): is every finite tree graceful? | C3 every parent array on ≤ 9 vertices is graceful: `lean-verified`, kernel-only, complete enumeration · C4 concrete iso equivalence and graceful invariance: `lean-verified`; canonical n≤7 count de-risk stopped at a resource guard · C1 all trees through 24: `tested` · C2 full conjecture: `conjectured` |
| [hasse-stepanov](problems/hasse-stepanov/README.md) | Hasse's bound \|a_p\| ≤ 2√p for elliptic curves over F_p, and a toy run of Stepanov's polynomial method (computational phase only). | C1 Hasse bound for 5 ≤ p ≤ 1999: `tested` · C2 Stepanov auxiliary polynomial gives #{f^c = ±1} ≤ p/2 + C√p (81 systems): `tested` · C3 first Lean target, the Stepanov counting lemma (needs Mathlib): `conjectured` |
| [matmul-small-rank](problems/matmul-small-rank/README.md) | Fewest multiplications (tensor rank) for small matrix-multiplication formats; Lean verifier for bilinear schemes via the Brent equations. | C1 Strassen's ⟨2,2,2⟩ rank-7 scheme is correct over Int: `lean-verified` · C2 a flip-graph search reproduces the known ranks ⟨2,2,2⟩ = 7, ⟨2,2,3⟩ = 11, ⟨2,3,3⟩ = 15, ⟨3,3,3⟩ = 23, ⟨2,3,4⟩ = 20, ⟨3,3,4⟩ = 29, and ⟨4,4,4⟩ = 47 over F₂ (matches AlphaTensor; not a new record): `tested` · C3.1–C3.8 eight found schemes are kernel-checked (six over Int; ⟨3,3,3⟩ r23 and ⟨4,4,4⟩ r47 over F₂ only): `lean-verified` · C4 record-minus-one flip-graph walks from the catalogue records for ⟨2,5,5⟩, ⟨3,4,5⟩, ⟨3,5,5⟩, ⟨4,4,5⟩, ⟨4,5,5⟩, ⟨5,5,5⟩ found no improvement (24 runs, ~5×10¹¹ flips; not an optimality claim): `tested` |
| [sat-kernel-verify](problems/sat-kernel-verify/README.md) | Independent Mathlib-free RUP checker, evaluated by Lean kernel reduction. | C1 checker soundness + PHP(4,3) UNSAT: `lean-verified`; C2 W(2,3)=9 and **W(2,4)=35**: `lean-verified`; C4 **W(3,3)=27**: `lean-verified` **offline** via 132 RUP chunks; C3 W(2,4) monolithic: **35.30 s, 3.46 GiB**; W(3,3) monolithic hit **28 GiB at 644.54 s** (`tested` resource use) |
| [wowii-graffiti](problems/wowii-graffiti/README.md) | Graffiti.pc's *Written on the Wall II* conjectures: 13 open graph-invariant inequalities checked on every connected graph with ≤ 11 vertices. | C1 conjecture 399c is false (11-vertex counterexample): `lean-verified` against Mathlib, outside this repo's CI; C2 infinite family: `informal`; C4 ten others hold for n ≤ 11: `tested` |

`problems/TEMPLATE/` is the starter layout for new problems.

### Lean modules

All of these are in `SchneewolfMath/` and are covered by the full
`./scripts/verify_lean.sh`. Problem notes record which offline and CI checks
were run for each milestone.
The default root, `SchneewolfMath.lean`, imports everything except the exhaustive
BB(4) assembly/leaves, W(3,3) certificate/upper-bound assembly, and graceful n=9 certificates/proof.
`SchneewolfMathBB4.lean` imports that root plus these offline results, exposing
`bb4`, `SchneewolfMath.Sat.vdw3_3`, and the graceful n≤9 headline.

| Module | Main theorem(s) | Statement |
|--------|-----------------|-----------|
| `SchneewolfMath.BusyBeaver.*` | `SchneewolfMath.BusyBeaver.bb2`, `bb3`, `bb4`, `champion2_halts`, `champion3_halts`, `champion4_halts` | BB(2) = 6, BB(3) = 21, BB(4) = 107: `lean-verified`, kernel-only. Exhaustive kernel checks cover all 2-, 3-, and (via slim TNF, 858,909 leaves matching Coq-BB5) 4-state machines; the two REPWL holdouts are proved nonhalting individually. Axioms: propext, Quot.sound (bb2/bb3), + Classical.choice (bb4) |
| `SchneewolfMath.Basic` | `SchneewolfMath.add_zero_right` | `n + 0 = n` (toolchain sanity check) |
| `SchneewolfMath.SumOdds` | `SchneewolfMath.sumOdds_eq_sq` | The sum of the first n odd numbers is n² |
| `SchneewolfMath.Sqrt2` | `sqrt2_irrational` (root namespace) | `a * a = 2 * (b * b) → a = 0 ∧ b = 0` over `Nat` |
| `SchneewolfMath.GoldbachOther` | `SchneewolfMath.goldbach_other_counterexample_5777`, `SchneewolfMath.goldbach_other_conjecture_false` | 5777 is an odd composite that is not p + 2k², so the conjecture is false (kernel `decide`, no `native_decide`) |
| `SchneewolfMath.Graceful.*` | `every_tree_graceful_le_N`, `every_tree_graceful_le_8`, `every_tree_graceful_le_9`, `allParentArrays_complete` | All parent arrays through 9 vertices are graceful, kernel-only; n=8 uses 24 × 210 rows and n=9 uses 240 × 168 rows. Structural concatenation proves coverage. Hosted CI proves n≤8 and compiles the n≤9 statement; the n≤9 proof is offline-only. Axioms: propext, Quot.sound. |
| `SchneewolfMath.Sat.*` | `SchneewolfMath.Sat.checkRup_sound`, `vdw_2_3`, `vdw2_4_35_unsat`, `vdw2_4`, `w33_27_unsat`, `vdw3_3` | W(2,3) = 9, W(2,4) = 35, and W(3,3) = 27, kernel-only with proved encodings and AP-free witnesses. W(2,4) checks monolithically in 35.30 s / 3.46 GiB. W(3,3) uses 132 checked RUP chunks after a monolithic 28 GiB limit; its upper bound and final theorem are offline-only. No Mathlib. |
| `SchneewolfMath.MatMul` | `SchneewolfMath.MatMul.checkBrent_sound`, `SchneewolfMath.MatMul.strassen_correct` | A kernel-decidable Brent-equation checker is sound: `checkBrent s = true → runScheme s A B = matMul A B` for all integer A, B; hence Strassen's 7-multiplication scheme is correct (plus a mod-q variant and a rejected corrupted scheme) |
| `SchneewolfMath.MatMulSchemes.*` (8 generated files) | `scheme_2x2x2_r7_int_correct`, `scheme_2x2x3_r11_int_correct`, `scheme_2x3x3_r15_int_correct`, `scheme_3x3x3_r23_int_correct`, `scheme_2x3x4_r20_int_correct`, `scheme_3x3x4_r29_int_correct`, `scheme_3x3x3_r23_f2_correct`, `scheme_4x4x4_r47_f2_correct` | Flip-graph-found schemes compute A·B for all integer A, B; the two `_f2` ones (including ⟨4,4,4⟩ rank 47) compute it mod 2. Generated by `to_lean.py`, not hand-written |

## Claim status lifecycle

Every claim in `problems/<slug>/claims/` carries an explicit status tag:

- `conjectured`: proposed statement, not yet tested
- `tested`: survived computational small-case / counterexample checks (`scripts/`)
- `informal`: a human/agent proof sketch exists, not yet formalized
- `lean-verified`: compiled by Lean 4 via `./scripts/verify_lean.sh` with zero `sorry`/`admit` and standard axioms only
- `refuted`: counterexample found and recorded in `scripts/` + `NOTES.md`

## Structure

```text
├── README.md
├── LICENSE                     # MIT
├── lean-toolchain              # Pinned Lean 4 version (v4.19.0)
├── lakefile.toml               # Lake project config (SchneewolfMath, no dependencies)
├── lake-manifest.json
├── SchneewolfMath.lean         # Default / CI root, including BB4 infrastructure
├── SchneewolfMathBB4.lean      # Offline root, including exhaustive BB4, W(3,3), and graceful n=9
├── SchneewolfMath/             # Formalized Lean 4 modules
│   ├── Basic.lean
│   ├── SumOdds.lean
│   ├── Sqrt2.lean
│   ├── GoldbachOther.lean
│   ├── MatMul.lean
│   └── MatMulSchemes/          # generated by problems/matmul-small-rank/scripts/to_lean.py
├── problems/                   # Open-problem investigations
│   ├── TEMPLATE/               # Starter layout: README, NOTES, claims/, scripts/
│   ├── cubic-prime-factors/    # README, NOTES, claims/, scripts/verify.py
│   ├── goldbach-odd-composite/ # README, NOTES, scripts/verify.py
│   ├── hasse-stepanov/         # README, NOTES, claims/, scripts/, run logs
│   └── matmul-small-rank/      # README, NOTES, claims/, scripts/ (flip-graph search, lifting, Lean export), engine/ (C search), runs/
├── scripts/
│   ├── verify_lean.sh          # Full gate; --ci excludes exhaustive BB4, W(3,3), and graceful n=9 proofs
│   ├── axiom_headlines.txt     # Full kernel audit, including bb4
│   └── axiom_headlines_ci.txt  # Full list minus explicit offline headlines
└── .github/
    └── workflows/
        └── verify.yml          # Hosted CI: Lean --ci gate + Python checks
```

## Reproduce / verify

### Lean

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager). It picks up the toolchain from `lean-toolchain`:
   ```bash
   curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
   ```
2. Run the **full offline / large-machine gate** (the default):
   ```bash
   ./scripts/verify_lean.sh
   ```
   It builds both roots and every module under `SchneewolfMath/`, including
   `bb4`. The source scan rejects `sorry`/`admit`, declared axioms, and native or
   foreign proof shortcuts across **all** sources. The kernel audit rejects local
   axiom declarations and checks the transitive dependencies of every theorem in
   `scripts/axiom_headlines.txt` against `propext`, `Classical.choice`, and
   `Quot.sound`. Claim-file theorem references must be covered by that full list.

   GitHub-hosted CI instead runs:
   ```bash
   ./scripts/verify_lean.sh --ci
   ```
   This builds all modules except exhaustive BB(4), W(3,3)'s certificate and
   upper-bound/final assembly, and the full root. It uses
   `scripts/axiom_headlines_ci.txt`, enforced to be exactly the full list minus
   an explicit offline allowlist. The source scan still includes every file.
   BB(2), BB(3), W(2,3), W(2,4), the three-color encoding and lower bound,
   generic RUP/chunk soundness, `tnf4_coverage`, and both `BB4Hard` nonhalting
   proofs remain in the CI audit. The W(3,3) monolithic attempt hit 28 GiB;
   its final proof uses 132 independent chunks, each checked under a 3 GiB
   RSS guard. See the [SAT experiment](problems/sat-kernel-verify/README.md)
   for its detached build commands and receipts.

   `lake build` (or `lake build SchneewolfMath`) selects the CI library;
   `lake build SchneewolfMathBB4` selects the full library. Use the verification
   scripts for builds with at most four compiler processes plus policy/axiom checks.
   BB(3) fits hosted CI in about 2.5 hours. The 601-module exhaustive BB(4) build
   (including assembly) takes about 20 hours cold: the hosted 4-core / 16 GB
   runner timed out at 6 hours after only about 150 modules. Full BB(4)
   verification therefore runs offline on a large machine (or a suitably sized
   self-hosted runner), not in the push/PR workflow.

   Local full-gate receipt from the completed BB(4) verification (Dec. 4, 2026):
   ```text
   ./scripts/verify_lean.sh
   bb4 : BB 4 107
   'SchneewolfMath.BusyBeaver.bb4' depends on axioms: [propext, Classical.choice, Quot.sound]
   OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
   ```
3. To inspect a single theorem's axioms yourself, make a scratch file outside the library, e.g. `/tmp/Axioms.lean`:
   ```lean
   import SchneewolfMath
   #print axioms SchneewolfMath.goldbach_other_conjecture_false
   ```
   and run it from the repo root:
   ```bash
   lake env lean /tmp/Axioms.lean
   # 'SchneewolfMath.goldbach_other_conjecture_false' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   To inspect W(3,3), build `+SchneewolfMath.Sat.VdW3` offline, import
   `SchneewolfMath.Sat.VdW3`, and print axioms of `SchneewolfMath.Sat.vdw3_3`.
   To inspect `bb4`, use `import SchneewolfMathBB4` and
   `#print axioms SchneewolfMath.BusyBeaver.bb4` after building the full target.

### Python scripts

All scripts use only the Python 3 standard library (3.10+), are deterministic, and exit nonzero if any check fails. Run from the repo root:

```bash
python3 problems/busy-beaver/scripts/verify.py                    # champions + exhaustive BB2 and BB3 TNF coverage
python3 problems/cubic-prime-factors/scripts/verify.py              # ~3 s; optional arg LIMIT (default 5000)
python3 problems/goldbach-odd-composite/scripts/verify.py           # <1 s; optional arg LIMIT (default 10^6)
python3 problems/hasse-stepanov/scripts/hasse_check.py              # ~12 s; args [PMAX] [SAMPLES] [EXHAUSTIVE_MAX]
python3 problems/hasse-stepanov/scripts/stepanov_toy.py --quick     # ~11 s; p = 53, 101, 211
python3 problems/hasse-stepanov/scripts/stepanov_toy.py             # full run, ~12 min
python3 problems/matmul-small-rank/scripts/strassen_check.py        # <1 s
python3 problems/matmul-small-rank/scripts/flipgraph.py --selftest  # <1 s; <2,2,2> rank 8 -> 7 + invariant checks
```

`cubic-prime-factors/scripts/verify.py` will also cross-check against `sympy` if it is installed. That is optional. CI runs every command above except the full Stepanov run. It also lifts the committed ⟨2,2,2⟩ F₂ scheme to Z with `lift.py`.

## License

[MIT](LICENSE). Copyright (c) 2026 Schneewolf Labs.
