# schneewolf-labs/math

Formal mathematics, Lean 4 proofs, and open-problem research workspace for **Vera** and Schneewolf Labs.

## Structure

```text
├── lean-toolchain          # Pinned Lean 4 version
├── lakefile.toml           # Lake project config (SchneewolfMath)
├── SchneewolfMath.lean     # Root Lean library module
├── SchneewolfMath/         # Formalized Lean 4 modules
├── problems/               # Open-problem investigations (claim families, notes, scripts)
│   └── TEMPLATE/           # Starter layout for each new problem
└── scripts/
    └── verify_lean.sh      # Ground-truth gate: lake build + sorry/admit/axiom checks
```

## Claim Status Lifecycle

Every claim in `problems/<slug>/claims/` carries an explicit status tag:

- `conjectured` — proposed statement, not yet tested
- `tested` — survived computational small-case / counterexample checks (`scripts/verify.py`)
- `informal` — human/agent proof sketch exists, not yet formalized
- `lean-verified` — compiled by Lean 4 via `./scripts/verify_lean.sh` with zero `sorry`/`admit` and standard axioms only
- `refuted` — counterexample found and recorded in `scripts/` + `NOTES.md`

## Verification

```bash
./scripts/verify_lean.sh
```

A theorem is not considered proved unless `./scripts/verify_lean.sh` exits 0 and `#print axioms` shows only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
