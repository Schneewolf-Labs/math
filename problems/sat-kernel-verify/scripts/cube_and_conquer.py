#!/usr/bin/env python3
"""Untrusted cube-and-conquer driver; all composition is checked in Lean.

Cube format: one conjunction per line, signed DIMACS literals terminated by 0;
blank lines and 'c' comments are ignored. A line '0' is the empty (true) cube.
The cover is the CNF containing the negation of every cube, WITHOUT the base.
No disjointness, consistency, or completeness of the supplied cubes is trusted.
Only RUP-only LRAT is supported, as in lrat_to_lean.py. This monolithic-per-leaf
driver is for small validation runs; large leaves may need checked checkpoints.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from lrat_to_lean import emit, emit_cnf, lean_clause, read_cnf, read_lrat


def read_cubes(path, variables):
    cubes = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        words = line.split()
        if not words or words[0] == "c":
            continue
        literals = list(map(int, words))
        if literals[-1] != 0 or 0 in literals[:-1]:
            raise ValueError(f"cube line {number}: expected literals followed by one 0")
        if any(abs(lit) > variables for lit in literals[:-1]):
            raise ValueError(f"cube line {number}: literal exceeds base variable count")
        cubes.append(literals[:-1])
    return cubes


def dimacs(variables, clauses):
    return f"p cnf {variables} {len(clauses)}\n" + "".join(
        " ".join(map(str, clause + [0])) + "\n" for clause in clauses)


def instances(base, cubes):
    yield "cover", [[-lit for lit in cube] for cube in cubes]
    for i, cube in enumerate(cubes):
        yield f"leaf{i:03d}", base + [[lit] for lit in cube]


def lean_sources(directory, cubes, prefix, module):
    """Emit separate leaf checking modules and a proof-only assembly."""
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", prefix):
        raise ValueError("invalid Lean declaration prefix")
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*(?:\.[a-zA-Z][a-zA-Z0-9_]*)*", module):
        raise ValueError("invalid Lean module prefix")
    end = "end SchneewolfMath.Sat\n"
    sources = {}
    source = emit_cnf(directory / "base.cnf", prefix).removesuffix(end)
    source = source.replace("import SchneewolfMath.Sat.Cnf",
                            "import SchneewolfMath.Sat.CubeAndConquer")
    for i, cube in enumerate(cubes):
        source += f"def {prefix}Cube{i:03d} : Cube := {lean_clause(cube)}\n\n"
    names = ", ".join(f"{prefix}Cube{i:03d}" for i in range(len(cubes)))
    source += f"def {prefix}Cubes : List Cube := [{names}]\n\n"
    sources["Input.lean"] = source + end
    for name, _ in instances([], cubes):
        label = name[0].upper() + name[1:]
        decl = prefix + label
        sources[label + "Data.lean"] = emit(directory / (name + ".cnf"),
                                             directory / (name + ".lrat"), decl)
        formula = (f"negatedCubes {prefix}Cubes" if name == "cover" else
                   f"{prefix}Cnf ++ cubeClauses {prefix}Cube{name[4:]}")
        sources[label + ".lean"] = (
            f"import {module}.Input\nimport {module}.{label}Data\n\n"
            "namespace SchneewolfMath.Sat\n\n"
            f"theorem {decl}_cnf_eq : ({formula}) = {decl}Cnf := by decide +kernel\n\n"
            "set_option maxHeartbeats 0 in\n"
            f"theorem {decl}_unsat : ({formula}).Unsat := by\n"
            f"  rw [{decl}_cnf_eq]\n"
            f"  exact checkRup_sound {decl}Cnf {decl}Proof (by decide +kernel)\n\n" + end)
    imports = f"import {module}.Cover\n" + "".join(
        f"import {module}.Leaf{i:03d}\n" for i in range(len(cubes)))
    source = imports + "\nnamespace SchneewolfMath.Sat\n\n"
    source += (f"theorem {prefix}_unsat : {prefix}Cnf.Unsat := by\n"
               f"  apply cubeAndConquer_sound {prefix}Cnf {prefix}Cubes ?_ {prefix}Cover_unsat\n"
               "  intro cube hc\n"
               f"  simp only [{prefix}Cubes, List.mem_cons, List.not_mem_nil, or_false] at hc\n")
    if cubes:
        source += "  rcases hc with " + " | ".join("rfl" for _ in cubes) + "\n"
        for i in range(len(cubes)):
            source += f"  · exact {prefix}Leaf{i:03d}_unsat\n"
    else:
        source += "  exact False.elim hc\n"
    sources["Assembly.lean"] = source + "\n" + end
    return sources


def generate(base_path, cubes_path, output, lean_dir, prefix, module,
             cadical="cadical", timeout=300, reuse=False):
    variables, base = read_cnf(base_path)
    cubes = read_cubes(cubes_path, variables)
    # Stage the whole run: a SAT/unknown/malformed result must not publish a new
    # partial assembly, and an old LRAT file must never mask solver failure.
    with tempfile.TemporaryDirectory(prefix="cube-and-conquer-") as temp:
        stage = Path(temp)
        (stage / "base.cnf").write_text(dimacs(variables, base))
        (stage / "cubes.txt").write_text(cubes_path.read_text())
        stats = []
        for name, clauses in instances(base, cubes):
            cnf, lrat = stage / (name + ".cnf"), stage / (name + ".lrat")
            cnf.write_text(dimacs(variables, clauses))
            if reuse:
                shutil.copyfile(output / lrat.name, lrat)
            else:
                with (stage / (name + ".log")).open("w") as log:
                    result = subprocess.run([str(cadical), "--lrat", "--no-binary", str(cnf), str(lrat)],
                                            stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
                if result.returncode != 20:
                    raise ValueError(f"{name}: CaDiCaL returned {result.returncode}, expected 20 (UNSAT)")
            steps = read_lrat(lrat, variables, clauses)
            stats.append(dict(name=name, clauses=len(clauses), additions=len(steps),
                              lrat_bytes=lrat.stat().st_size,
                              cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                              lrat_sha256=hashlib.sha256(lrat.read_bytes()).hexdigest()))
        sources = lean_sources(stage, cubes, prefix, module)
        manifest = dict(variables=variables, base_clauses=len(base), cubes=cubes,
                        solver_flags=["--lrat", "--no-binary"], instances=stats)
        (stage / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        output.mkdir(parents=True, exist_ok=True)
        lean_dir.mkdir(parents=True, exist_ok=True)
        for artifact in stage.iterdir():
            shutil.copyfile(artifact, output / artifact.name)
        for name, source in sources.items():
            (lean_dir / name).write_text(source)
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("cubes", type=Path)
    parser.add_argument("output", type=Path, help="CNFs, LRATs, logs, and manifest directory")
    parser.add_argument("--lean-dir", required=True, type=Path)
    parser.add_argument("--module-prefix", required=True)
    parser.add_argument("--prefix", required=True)
    parser.add_argument("--cadical", default="cadical")
    parser.add_argument("--timeout", type=float, default=300, help="seconds per solver invocation")
    parser.add_argument("--reuse-certificates", action="store_true",
                        help="offline regeneration from existing output LRATs; do not run a solver")
    args = parser.parse_args()
    try:
        result = generate(args.base, args.cubes, args.output, args.lean_dir, args.prefix,
                          args.module_prefix, args.cadical, args.timeout, args.reuse_certificates)
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
