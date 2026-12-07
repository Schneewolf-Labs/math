# C1: RUP soundness and PHP(4,3)

- **Status:** `lean-verified`
- **Dependencies:** Lean 4.19.0 core, the SAT vocabulary; no Mathlib.
- **Statement:** every accepted RUP proof refutes its input CNF. In particular,
  the standard 12-variable PHP(4,3) CNF is unsatisfiable.

```lean
SchneewolfMath.Sat.checkRup_sound (c : Cnf) (proof : RupProof) :
  checkRup c proof = true → c.Unsat
SchneewolfMath.Sat.php43_unsat : phpCnf.Unsat
```

Evidence: `SchneewolfMath/Sat/RupChecker.lean` proves soundness for all inputs;
`SchneewolfMath/Sat/Php43.lean` checks the 15-line CaDiCaL certificate with
`decide +kernel`. Both names are in the full and CI headline audits. See
`../NOTES.md` and `../receipts/` for measurements and gate evidence.
`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both.

The PHP claim is CNF-level: the human-readable variable mapping and standard
occupancy/exclusion clauses are recorded in the generator and README. A
general pigeonhole encoding-equivalence theorem is not claimed here.
