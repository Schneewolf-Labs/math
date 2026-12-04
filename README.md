# Schneewolf Labs math notebook

[![verify](https://github.com/Schneewolf-Labs/math/actions/workflows/verify.yml/badge.svg)](https://github.com/Schneewolf-Labs/math/actions/workflows/verify.yml)

This repo is Schneewolf Labs' open notebook for research on open problems and for formal verification in Lean 4 (v4.19.0, no Mathlib). The workflow is: **falsify computationally first, then formalize.** A claim is first attacked with small, deterministic scripts that look for counterexamples. Only claims that survive get a proof sketch and, if feasible, a Lean formalization. **Nothing counts as proved until the Lean kernel accepts it.**

## How this repo is made (AI disclosure)

The research, scripts and Lean proofs here are produced largely by **AI agents**: an operator agent named Vera supervises Claude and Codex code agents. Schneewolf Labs provides human direction.

What that means for you as a reader:

- Results tagged **`lean-verified`** have been checked by the Lean kernel (see [Reproduce / verify](#reproduce--verify)). You can re-check them yourself.
- Anything tagged **`tested`**, **`informal`** or **`conjectured`** is **not a proof**. These are computational evidence, proof sketches or open statements, and they may contain mistakes. Notes marked "from memory, not re-checked" are exactly that.

## Problem index

| Problem | What it is | Claims (status as written in the claim files) |
|---------|------------|-----------------------------------------------|
| [busy-beaver](problems/busy-beaver/README.md) | Maximum halting runtime of two-symbol Turing machines, counting the final halt instruction. Independent kernel-only replication (prior Lean BB(4): Fornet 2026; Coq-BB5). | C1 BB(2) = 6: `lean-verified` · C2 BB(3) = 21: `lean-verified` · C4 BB(4) = 107: `lean-verified`; champion runtimes 6, 21, 107 `lean-verified` (C3 is the computational survey) |
| [cubic-prime-factors](problems/cubic-prime-factors/README.md) | Does n³ + n + 1 always have at most two distinct prime factors? No: n = 13 gives 2211 = 3 · 11 · 67. | C1 ω(f(n)) ≤ 2: `refuted` · C2 local divisibility by 2, 3, 5, 7, 9: `informal` · C3 ω(f(n)) is unbounded: `informal` · C4 root counts of x³+x+1 mod p: `tested` · C5 infinitely many n with f(n) prime / ω ≤ 2: `conjectured` |
| [goldbach-odd-composite](problems/goldbach-odd-composite/README.md) | Goldbach's "other conjecture": every odd composite is p + 2k². False; 5777 and 5993 are the only counterexamples ≤ 10⁶. | *No `claims/` directory; status taken from its README/NOTES.* Computationally `refuted`. The 5777 counterexample is `lean-verified` in `SchneewolfMath/GoldbachOther.lean`. 5993 is not formalized. |
| [hasse-stepanov](problems/hasse-stepanov/README.md) | Hasse's bound \|a_p\| ≤ 2√p for elliptic curves over F_p, and a toy run of Stepanov's polynomial method (computational phase only). | C1 Hasse bound for 5 ≤ p ≤ 1999: `tested` · C2 Stepanov auxiliary polynomial gives #{f^c = ±1} ≤ p/2 + C√p (81 systems): `tested` · C3 first Lean target, the Stepanov counting lemma (needs Mathlib): `conjectured` |
| [matmul-small-rank](problems/matmul-small-rank/README.md) | Fewest multiplications (tensor rank) for small matrix-multiplication formats; Lean verifier for bilinear schemes via the Brent equations. | C1 Strassen's ⟨2,2,2⟩ rank-7 scheme is correct over Int: `lean-verified` · C2 a flip-graph search reproduces the known ranks ⟨2,2,2⟩ = 7, ⟨2,2,3⟩ = 11, ⟨2,3,3⟩ = 15, ⟨3,3,3⟩ = 23, ⟨2,3,4⟩ = 20, ⟨3,3,4⟩ = 29, and ⟨4,4,4⟩ = 47 over F₂ (matches AlphaTensor; not a new record): `tested` · C3.1–C3.8 eight found schemes are kernel-checked (six over Int; ⟨3,3,3⟩ r23 and ⟨4,4,4⟩ r47 over F₂ only): `lean-verified` · C4 record-minus-one flip-graph walks from the catalogue records for ⟨2,5,5⟩, ⟨3,4,5⟩, ⟨3,5,5⟩, ⟨4,4,5⟩, ⟨4,5,5⟩, ⟨5,5,5⟩ found no improvement (24 runs, ~5×10¹¹ flips; not an optimality claim): `tested` |

`problems/TEMPLATE/` is the starter layout for new problems.

### Lean modules

All of these are in `SchneewolfMath/`, imported by `SchneewolfMath.lean`, and pass `./scripts/verify_lean.sh`.

| Module | Main theorem(s) | Statement |
|--------|-----------------|-----------|
| `SchneewolfMath.BusyBeaver.*` | `SchneewolfMath.BusyBeaver.bb2`, `bb3`, `bb4`, `champion2_halts`, `champion3_halts`, `champion4_halts` | BB(2) = 6, BB(3) = 21, BB(4) = 107: `lean-verified`, kernel-only. Exhaustive kernel checks cover all 2-, 3-, and (via slim TNF, 858,909 leaves matching Coq-BB5) 4-state machines; the two REPWL holdouts are proved nonhalting individually. Axioms: propext, Quot.sound (bb2/bb3), + Classical.choice (bb4) |
| `SchneewolfMath.Basic` | `SchneewolfMath.add_zero_right` | `n + 0 = n` (toolchain sanity check) |
| `SchneewolfMath.SumOdds` | `SchneewolfMath.sumOdds_eq_sq` | The sum of the first n odd numbers is n² |
| `SchneewolfMath.Sqrt2` | `sqrt2_irrational` (root namespace) | `a * a = 2 * (b * b) → a = 0 ∧ b = 0` over `Nat` |
| `SchneewolfMath.GoldbachOther` | `SchneewolfMath.goldbach_other_counterexample_5777`, `SchneewolfMath.goldbach_other_conjecture_false` | 5777 is an odd composite that is not p + 2k², so the conjecture is false (kernel `decide`, no `native_decide`) |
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
├── SchneewolfMath.lean         # Root Lean library module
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
│   └── verify_lean.sh          # Ground-truth gate: lake build + sorry/admit/axiom checks
└── .github/
    └── workflows/
        └── verify.yml          # CI: Lean gate + Python checks
```

## Reproduce / verify

### Lean

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager). It picks up the toolchain from `lean-toolchain`:
   ```bash
   curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
   ```
2. Run the gate:
   ```bash
   ./scripts/verify_lean.sh
   ```
   It builds every module under `SchneewolfMath/`, fails on any `sorry`/`admit` or source-level `axiom` declaration, and then runs a kernel-level check. That check imports the whole library and fails if any constant declared in a `SchneewolfMath` module is an axiom or depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (this catches `sorryAx` and `native_decide`'s `Lean.ofReduceBool`).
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
