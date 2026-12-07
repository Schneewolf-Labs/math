#!/usr/bin/env python3
"""Translate DIMACS and text RUP-only LRAT to literal Lean data (untrusted).

The kernel does not parse files or trust this script. Each hint is translated
from an LRAT ID to a zero-based index in the checker's prepended database.
Deletion records are honored for reference validation; the checker can retain
deleted clauses because they were already proved consequences of the input.
"""
import argparse
from pathlib import Path
import re


def read_cnf(path):
    header = None
    tokens = []
    for line in path.read_text().splitlines():
        words = line.split()
        if not words or words[0] == "c":
            continue
        if words[0] == "p":
            if header is not None or len(words) != 4 or words[1] != "cnf":
                raise ValueError("invalid/duplicate DIMACS header")
            header = tuple(map(int, words[2:]))
            if min(header) < 0:
                raise ValueError("negative DIMACS size")
        else:
            if header is None:
                raise ValueError("clauses before DIMACS header")
            tokens.extend(map(int, words))
    if header is None:
        raise ValueError("missing DIMACS header")
    clauses, clause = [], []
    for literal in tokens:
        if literal == 0:
            clauses.append(clause)
            clause = []
        else:
            if abs(literal) > header[0]:
                raise ValueError("literal exceeds declared variable count")
            clause.append(literal)
    if clause or len(clauses) != header[1]:
        raise ValueError("unterminated clause or wrong DIMACS clause count")
    return header[0], clauses


def read_lrat(path, variables, clauses):
    database = list(range(1, len(clauses) + 1))
    active = set(database)
    last_id = len(clauses)
    steps = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        words = line.split()
        if not words or words[0] == "c":
            continue
        if len(words) > 1 and words[1] == "d":
            deletion = list(map(int, words[2:]))
            if not deletion or deletion[-1] != 0 or any(i <= 0 for i in deletion[:-1]):
                raise ValueError(f"line {number}: invalid deletion")
            active.difference_update(deletion[:-1])
            continue
        values = list(map(int, words))
        if len(values) < 3 or values.count(0) != 2 or values[-1] != 0:
            raise ValueError(f"line {number}: expected clause 0 hints 0")
        ident = values[0]
        if ident <= last_id:
            raise ValueError(f"line {number}: non-increasing clause ID")
        split = values.index(0)
        clause, hints = values[1:split], values[split + 1:-1]
        if any(abs(lit) > variables for lit in clause):
            raise ValueError(f"line {number}: variable out of range")
        if any(h <= 0 for h in hints):
            raise ValueError(f"line {number}: RAT/negative hints are unsupported")
        if any(h not in active for h in hints):
            raise ValueError(f"line {number}: missing, deleted, or forward hint")
        if steps and not steps[-1][0]:
            raise ValueError(f"line {number}: addition after empty clause")
        steps.append((clause, [database.index(h) for h in hints]))
        database.insert(0, ident)
        active.add(ident)
        last_id = ident
    if not steps or steps[-1][0]:
        raise ValueError("proof must end with an empty clause")
    return steps


def lean_clause(clause):
    return "[" + ", ".join(f"({abs(l)}, {'true' if l > 0 else 'false'})"
                            for l in clause) + "]"


def emit_cnf(cnf_path, prefix):
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", prefix):
        raise ValueError("invalid Lean declaration prefix")
    _, clauses = read_cnf(cnf_path)
    literal = ",\n  ".join(map(lean_clause, clauses))
    return ("import SchneewolfMath.Sat.Cnf\n\n"
            "namespace SchneewolfMath.Sat\n\n"
            f"def {prefix}Cnf : Cnf := [\n  {literal}\n]\n\n"
            "end SchneewolfMath.Sat\n")


def emit(cnf_path, lrat_path, prefix, cnf_module=None):
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", prefix):
        raise ValueError("invalid Lean declaration prefix")
    if cnf_module is not None and not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*(?:\.[a-zA-Z][a-zA-Z0-9_]*)*", cnf_module):
        raise ValueError("invalid Lean CNF module")
    variables, clauses = read_cnf(cnf_path)
    steps = read_lrat(lrat_path, variables, clauses)
    cnf = ",\n  ".join(map(lean_clause, clauses))
    def literal(part):
        return ",\n  ".join(f"({lean_clause(c)}, {h})" for c, h in part)
    if len(steps) <= 1024:
        proof_source = f"def {prefix}Proof : RupProof := [\n  {literal(steps)}\n]\n\n"
    else:
        # Bound elaboration of list notation, without partitioning proof checking.
        # The upper theorem still reduces one checkRup over the complete list.
        parts = [steps[i:i + 128] for i in range(0, len(steps), 128)]
        proof_source = "".join(
            f"def {prefix}ProofData{i} : RupProof := [\n  {literal(part)}\n]\n\n"
            for i, part in enumerate(parts))
        joined = " ++\n  ".join(f"{prefix}ProofData{i}" for i in range(len(parts)))
        proof_source += f"def {prefix}Proof : RupProof :=\n  {joined}\n\n"
    imports = "import SchneewolfMath.Sat.RupChecker\n"
    if cnf_module is not None:
        imports += f"import {cnf_module}\n"
    cnf_source = "" if cnf_module is not None else f"def {prefix}Cnf : Cnf := [\n  {cnf}\n]\n\n"
    return (imports + "\n" +
            f"-- Generated by lrat_to_lean.py from {cnf_path.name} / {lrat_path.name}.\n"
            f"-- {variables} variables, {len(clauses)} input clauses, {len(steps)} RUP additions.\n"
            "namespace SchneewolfMath.Sat\n\n"
            + cnf_source + proof_source +
            "end SchneewolfMath.Sat\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("lrat", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prefix", required=True)
    parser.add_argument("--cnf-module", help="import the input literal from a separate module")
    parser.add_argument("--cnf-output", type=Path, help="output path for that input module")
    args = parser.parse_args()
    if bool(args.cnf_module) != bool(args.cnf_output):
        parser.error("--cnf-module and --cnf-output must be supplied together")
    try:
        source = emit(args.cnf, args.lrat, args.prefix, args.cnf_module)
        if args.cnf_output:
            args.cnf_output.write_text(emit_cnf(args.cnf, args.prefix))
    except ValueError as error:
        parser.error(str(error))
    args.output.write_text(source)


if __name__ == "__main__":
    main()
