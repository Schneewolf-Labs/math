# SAT certificates checked in the Lean kernel

**Status:** W(2,3) = 9 and **W(2,4) = 35 are kernel-verified**, Mathlib-free,
in Lean 4.19.0. Our small structural RUP checker verifies the complete 34 KB
W(2,4) certificate using one `decide +kernel`: **35.30 s, 3.46 GiB peak RSS**.
No certificate splitting was needed. These are known combinatorial values;
the result concerns feasibility of kernel-only certificate checking.

| Claim | Statement | Status |
|---|---|---|
| [C1](claims/c1-rup-php43.md) | RUP soundness and PHP(4,3) UNSAT, kernel-only | `lean-verified` |
| [C2](claims/c2-vdw.md) | W(2,3) = 9 and W(2,4) = 35 with verified encodings and witnesses | `lean-verified` |
| [C3](claims/c3-scaling.md) | Monolithic W(2,4) checking: 34 KB, 35.30 s, 3.46 GiB | `tested` resource use; instance theorem `lean-verified` |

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
soundness theorem, evaluated wholly by kernel reduction. Phase 2 succeeds on
W(2,4) monolithically, below the planned 30 GB budget. Cost-partitioned module
splitting, as used for this repository's BB(4) verification, remains future work
for larger certificates. Different instances and Lean versions preclude a
controlled performance comparison with the cited experiments.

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
- `VdW4Defs.lean` defines increasing equally spaced monochromatic quadruples
  and the least-number specification of W(2,4). `VdW4Encoding.lean` proves that
  every AP-free coloring models the encoder, so UNSAT forces a monochromatic AP.
  `VdW4Upper.lean` proves exact equality with the embedded 35-variable,
  374-clause CNF, then checks the entire refutation. Its 637 LRAT records contain
  477 RUP additions and 160 deletion records; there are no RAT steps.
  `VdW4.lean` kernel-checks the 34-position witness and proves minimality and
  `SchneewolfMath.Sat.vdw2_4 : W2_4 = 35`.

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

For W(2,4), regenerate in the encoder's exact order (ascending starts and
positive steps, negative clause first; variables 1..n represent positions 1..n):

```bash
python3 "$P/scripts/generate_vdw.py" 35 "$P/certificates/vdw_35_4.cnf" --length 4
python3 "$P/scripts/generate_vdw.py" 34 "$P/certificates/vdw_34_4.cnf" --length 4
"$CADICAL" --lrat --no-binary "$P/certificates/vdw_35_4.cnf" "$P/certificates/vdw_35_4.lrat"
# Exit 20 is expected. The regenerated LRAT matches the original recon byte-for-byte.
python3 "$P/scripts/lrat_to_lean.py" "$P/certificates/vdw_35_4.cnf" \
  "$P/certificates/vdw_35_4.lrat" SchneewolfMath/Sat/Certificates/VdW35.lean --prefix vdw35
```

Run potentially long builds detached. This command records each module's GNU
time measurements and terminates a compiler exceeding 28 GiB RSS; choose a fresh
profile directory each time:

```bash
setsid nohup python3 scripts/build_lean.py --jobs 1 \
  --target SchneewolfMath.Sat.VdW4 --profile /tmp/vdw24-profile \
  --max-rss-mib 28672 --enforce-rss > /tmp/vdw24-build.log 2>&1 < /dev/null &
# Poll /tmp/vdw24-build.log in separate calls. Cached modules are marked compiled=false.
```

With imports built, force re-elaboration for the monolithic measurement:

```bash
setsid nohup /usr/bin/time -v -o /tmp/vdw35-monolithic.time \
  lake env lean -j1 -s65536 SchneewolfMath/Sat/VdW4Upper.lean \
  > /tmp/vdw35-monolithic.log 2>&1 < /dev/null &
```

The upper theorem locally sets `maxHeartbeats 0`; no recursion-depth increase
or change to the phase-1 checker is required. The soundness proof, CNF equality,
UNSAT result, witness, monotonicity, least-number specification, and final value
are included in both headline lists and the CI gate.
