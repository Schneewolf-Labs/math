# SAT certificates checked in the Lean kernel

**Status:** phase 1, de-risking. Mathlib-free, Lean 4.19.0. Our own small
RUP checker and soundness proof check a real CaDiCaL PHP(4,3) certificate using
`decide +kernel`. This is a feasibility milestone, not a new combinatorial value
or a demonstration of large-certificate scalability.

| Claim | Statement | Status |
|---|---|---|
| [C1](claims/c1-rup-php43.md) | RUP soundness and PHP(4,3) UNSAT, kernel-only | `lean-verified` |
| [C2](claims/c2-vdw.md) | W(2,3) = 9 with a verified encoding | `conjectured` (implementation pending) |
| [C3](claims/c3-scaling.md) | Larger vdW or Schur S(4) via kernel-only module splitting | `conjectured` |

## Prior work and scope

SAT-certificate import into Lean is established work. Szeider's
[LRAT-Catcher, arXiv:2607.00815v1](https://arxiv.org/html/2607.00815v1)
uses Lean core's verified LRAT checker and establishes Schur S(4)=44 and Ramsey
R(4,4)=18 with native reflection. Its kernel mode reports 28.5 GB and 245 seconds
on a 22 KB Schur S(3) certificate and does not finish PHP(7,6). These are reported
measurements of that implementation, not measurements reproduced here or a
claim about PHP(4,3). The
[revised paper](https://arxiv.org/html/2607.00815v2) adds streaming, compaction,
and van der Waerden case studies; its large results retain native-evaluation
axioms. The companion [PBLean](https://github.com/leansolving/pblean) concerns
pseudo-Boolean/VeriPB certificates, rather than being another LRAT checker.

Our niche is modest: an independent Mathlib-free RUP implementation with a
soundness theorem, evaluated wholly by kernel reduction. Phase 2 intends to
apply the cost-partitioned module splitting developed for this repository's
BB(4) verification. Phase 1 does not establish that this will overcome the
published memory wall. Different instances and Lean versions preclude a
performance comparison with the cited experiments.

## Trust boundary and pipeline

- `SchneewolfMath/Sat/Cnf.lean` defines literals, clauses, assignments,
  satisfaction, and unsatisfiability in 22 plain lines. These definitions specify
  exactly what the UNSAT theorem means.
- `RupChecker.lean` uses lists and structural recursion. The hint list is the
  propagation fuel. Every checked addition is proved to follow from the current
  database; a checked empty clause closes the refutation. Invalid references,
  exhausted hints, nonunit residuals, and missing final empty clauses fail closed.
- CaDiCaL and the Python emitter are untrusted. The emitter translates text LRAT
  IDs into zero-based positions in a database that prepends new clauses. It
  rejects RAT/negative hints and references to missing/deleted clauses. Deletion
  records affect emitter validation, but Lean may safely retain proved clauses.
- The kernel receives literal data, never DIMACS/LRAT strings. `Php43.lean`
  applies the proved soundness theorem to a `decide +kernel` check. The PHP CNF
  has 12 variables, 4 occupancy clauses, and 18 pairwise exclusion clauses,
  with no symmetry-breaking assumptions. C1 is stated directly about this CNF.

The soundness invariant is elementary: in any hypothetical model of the
database, every literal in the false-assumption list is false. Removing such
literals preserves a true literal in each satisfied clause. A unit residual
therefore forces its literal, and an empty residual contradicts satisfaction.
Starting from a proposed clause's negation proves that clause is entailed;
induction over the certificate preserves the original model until the checked
empty clause rules it out. The proof quantifies over arbitrary certificates,
including malformed ones; the emitter is not part of that argument.

Reproduce from the repository root (Python standard library only):

```bash
export PATH="$HOME/.elan/bin:$PATH"
P=problems/sat-kernel-verify
CADICAL="$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical"
python3 "$P/scripts/generate_php.py" "$P/certificates/php43.cnf"
"$CADICAL" --lrat --no-binary "$P/certificates/php43.cnf" "$P/certificates/php43.lrat"
# CaDiCaL exits 20 for UNSAT (expected).
python3 "$P/scripts/lrat_to_lean.py" "$P/certificates/php43.cnf" \
  "$P/certificates/php43.lrat" SchneewolfMath/Sat/Certificates/Php43.lean --prefix php
lake build +SchneewolfMath.Sat.Certificates.Php43
/usr/bin/time -v lake env lean -j1 -s65536 SchneewolfMath/Sat/Php43.lean
python3 -m unittest discover -s "$P/scripts" -p 'test_*.py'
./scripts/verify_lean.sh --ci
./scripts/verify_lean.sh
```

The direct `lake env lean` invocation re-elaborates the theorem even when its
compiled module is cached. See [NOTES](NOTES.md) for measured costs and limits.
