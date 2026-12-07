# SAT certificates checked in the Lean kernel

**Status:** W(2,3) = 9, W(2,4) = 35, and **W(3,3) = 27 are kernel-verified**,
Mathlib-free, in Lean 4.19.0. W(3,3) is **offline-only**: its monolithic attempt
hit the 28 GiB guard after 644.54 s; 132 checked RUP chunks establish the result
with **2.29 GiB maximum per checking module** (624.00 s for the chunk build).
Our small structural RUP checker verifies the complete 34 KB
W(2,4) certificate using one `decide +kernel`: **35.30 s, 3.46 GiB peak RSS**.
W(2,4) needed no splitting; W(3,3) needed splitting. These are known
combinatorial values;
the result concerns feasibility of kernel-only certificate checking.

**Phase 4a:** proved cube-and-conquer composition now gives a second independent
W(2,4) upper-bound proof: four leaf certificates plus a separate cover certificate.
The new modules build in **78.65 s with two compiler slots**, with **2.93 GiB**
maximum RSS per module, and are included in hosted CI. This de-risks the
composition machinery; it does not establish Schur S(4) or its scaling costs.

| Claim | Statement | Status |
|---|---|---|
| [C1](claims/c1-rup-php43.md) | RUP soundness and PHP(4,3) UNSAT, kernel-only | `lean-verified` |
| [C2](claims/c2-vdw.md) | W(2,3) = 9 and W(2,4) = 35 with verified encodings and witnesses | `lean-verified` |
| [C3](claims/c3-scaling.md) | W(2,4) monolithic success; W(3,3) monolithic memory limit and chunked checking | `tested` resource use; instance theorems `lean-verified` |
| [C4](claims/c4-vdw33.md) | W(3,3) = 27 with a proved three-color encoding and witness | `lean-verified`, **offline-only upper bound/assembly** |
| [C5](claims/c5-cube-and-conquer.md) | Certified cube cover + independent leaf refutations imply UNSAT; second W(2,4) proof | `lean-verified`, **hosted CI** |
| [C6](claims/c6-schur-groundwork.md) | Schur encoding soundness and a 44-point witness; upper bound conditional | `lean-verified` groundwork, **no S(4) theorem** |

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
soundness theorem, evaluated wholly by kernel reduction. W(2,4) succeeds
monolithically below the planned 30 GB budget. W(3,3)
requires cost-partitioned RUP-prefix checks with literal database checkpoints
and proved deletion transitions, using the repository's bounded build scheduler.
Different instances and Lean versions preclude a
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

For W(3,3), `VdW3Encoding.lean` uses variables `3*i+c+1` for positions
`i : Fin n` and colors `c : Fin 3`. It emits occupancy clauses followed by
three negative clauses per AP, with no symmetry cuts. `w33_cnf_eq` kernel-checks
exact agreement with the 81-variable, 534-clause input. The 821,461-byte LRAT
contains 7,634 additions and 1,646 deletion records. `checkRupPrefix_sound` and
`retainClauses_sound` prove the checkpoint transitions used by
`checkRupChunk_sound`; the final database is exactly `[[]]`. Each of 132
checking modules is measured with a 3 GiB RSS guard. The 26-position witness
is checked separately in `VdW3Lower.lean`; `vdw3_3 : W3_3 = 27` proves the
least-number property. See [NOTES](NOTES.md) for the full measurements.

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

## W(3,3): offline reproduction and hosted CI boundary

The monolithic experiment failed at **644.54 s wall / 29,361,628 KiB RSS**
(28.00 GiB); it did not establish UNSAT. Its attempted source is preserved in
`experiments/W33Monolithic.lean`. The successful proof uses 132 chunks, with
both RUP-prefix acceptance and exact checkpoint equality reduced in the kernel.

```bash
python3 "$P/scripts/generate_vdw3.py" 27 "$P/certificates/w33_27.cnf"
python3 "$P/scripts/generate_vdw3.py" 26 "$P/certificates/w33_26.cnf"
"$CADICAL" --lrat --no-binary "$P/certificates/w33_27.cnf" "$P/certificates/w33_27.lrat"
# Exit 20 is expected. CNF and LRAT match the supplied recon byte-for-byte.
python3 "$P/scripts/lrat_to_lean.py" "$P/certificates/w33_27.cnf" \
  "$P/certificates/w33_27.lrat" SchneewolfMath/Sat/Certificates/W33.lean --prefix w33 \
  --cnf-module SchneewolfMath.Sat.Certificates.W33Input \
  --cnf-output SchneewolfMath/Sat/Certificates/W33Input.lean
python3 "$P/scripts/chunk_w33.py"
setsid nohup python3 scripts/build_lean.py --jobs 4 \
  --target SchneewolfMath.Sat.VdW3 --profile /tmp/w33-verify-profile \
  --max-rss-mib 3072 --enforce-rss > /tmp/w33-verify.log 2>&1 < /dev/null &
```

Use fresh profile directories. Poll the log in short calls. The final target
imports only the small input literal and checked chunks, not the full monolithic
proof data. To reproduce the deliberately expensive monolithic experiment,
first build `+SchneewolfMath.Sat.Certificates.W33` detached, then run
`lake env lean -j1 -s65536 problems/sat-kernel-verify/experiments/W33Monolithic.lean`
detached under `/usr/bin/time -v` and a suitable RSS guard.

Hosted CI includes encoding soundness, generic chunk soundness, the lower-bound
witness, and monotonicity. It excludes `Certificates.W33`, `W33Chunks.*`,
`VdW3Upper`, and `VdW3`; their headlines remain in the full offline list.
The source-policy scan still covers every library source. `SchneewolfMathBB4`
imports the completed W(3,3) theorem as well as exhaustive BB(4). The complete
BB(4) gate was not rerun for phase 3; the W(3,3) modules and their axiom
dependencies were checked separately, and `verify_lean.sh --ci` passed.
The cached CI gate took **17.30 s**, checked 76 headlines, and scanned all
1,061 library sources; all 31 Python tests also passed.

## Cube-and-conquer validation

`CubeAndConquer.lean` proves the composition from assignment semantics:

```lean
theorem cubeAndConquer_sound (base : Cnf) (cubes : List Cube)
    (leaves : ∀ cube ∈ cubes, (base ++ cubeClauses cube).Unsat)
    (cover : (negatedCubes cubes).Unsat) : base.Unsat
```

`cubeClauses` turns each literal into a unit clause. `negatedCubes` contains
one disjunction of opposite literals per cube. Its UNSAT means every assignment
satisfies some cube, so a hypothetical base model would satisfy a refuted leaf.
The cover is checked by the same RUP checker as the leaves; the Python script's
choice of cubes is outside the trust boundary.

The committed W(2,4) run splits on positions 1 and 2, using cubes `[1,2]`,
`[1,-2]`, `[-1,2]`, and `[-1,-2]`. `VdW4Cubes.lean` proves
`vdw2_4_35_unsat_via_cubes` and `vdw2_4_upper_via_cubes` without importing
the original W(2,4) certificate or theorem. `VdW35Cubes/` contains independent
leaf modules, a cover module, literal data, and a proof-only assembly.

```bash
P=problems/sat-kernel-verify
python3 "$P/scripts/cube_and_conquer.py" "$P/certificates/vdw_35_4.cnf" \
  "$P/certificates/vdw35_cubes.txt" "$P/certificates/vdw35_cubes" \
  --lean-dir SchneewolfMath/Sat/VdW35Cubes \
  --module-prefix SchneewolfMath.Sat.VdW35Cubes --prefix vdw35Cubes \
  --cadical "$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical"
# Add --reuse-certificates to regenerate offline without invoking CaDiCaL.
setsid nohup python3 scripts/build_lean.py --jobs 2 \
  --target SchneewolfMath.Sat.VdW4Cubes --profile /tmp/cubes-profile \
  --max-rss-mib 4096 --enforce-rss > /tmp/cubes-build.log 2>&1 < /dev/null &
python3 -m unittest discover -s "$P/scripts" -p 'test_*.py'
./scripts/verify_lean.sh --ci
```

Cube files use one zero-terminated conjunction per line, with DIMACS comments.
A line `0` is the empty cube; contradictory or overlapping cubes are allowed.
The driver stages outputs, requires solver exit 20, translates only RUP LRAT,
and emits exact-input equalities as well as checking/assembly modules. A SAT
cover, failed leaf, timeout, missing proof, or unsupported RAT proof aborts the
run. Offline regression tests exercise malformed input, solver failure, missing
coverage, and exact regeneration. Lean examples independently check empty,
incomplete, and contradictory covers. Large-leaf checkpoint integration and
large-cube scheduling remain future work.

## Schur groundwork after the cube milestone

The phase-4a milestone was committed as `38bb214` before adding
`SchurEncoding.lean`, `SchurLower.lean`, and `Schur.lean`. These establish the
requested four-color encoding, its soundness, exact agreement with the n=45
DIMACS input, and a direct kernel-checked n=44 lower witness. The variable order
is `(i-1)*4+c` for one-based position/color. Clauses are occupancy first, then
sums in ascending a, b, color order, with binary clauses when a=b.

```bash
python3 problems/sat-kernel-verify/scripts/generate_schur.py 44 \
  problems/sat-kernel-verify/certificates/schur44.cnf
python3 problems/sat-kernel-verify/scripts/generate_schur.py 45 \
  problems/sat-kernel-verify/certificates/schur45.cnf
lake build +SchneewolfMath.Sat.Schur
```

`schur4_upper_of_unsat` has an explicit UNSAT premise at 45. That premise is
**not proved here**. No Schur cube run was performed; the only Schur solver run
was a SAT search at 44 to discover the checked witness. All groundwork is in
hosted CI. See [C6](claims/c6-schur-groundwork.md) and [NOTES](NOTES.md).
