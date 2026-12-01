#!/usr/bin/env python3
"""Import a scheme from the FMM catalogue (https://fmm.univ-lille.fr/) as F2 JSON.

    python3 import_fmm.py 4x4x5 --out fmm_init/4x4x5.json [--cache fmm_cache]
                          [--out-int file_int.json] [--param l=1]

Stdlib only. The Maple file is never evaluated. A small recursive-descent parser
reads `Matrix(r, c, [[...]])` literals whose entries are arithmetic expressions
over integers, rationals and (only with --param) named symbols, using + - * / ( ).

Catalogue convention: each Triad([X, Y, Z]) has X shaped like A (n x m), Y like
B (m x p), and Z like the declared C, which is p x n.  The file's own check is
A.B = sum_t Tr(X_t^T A) Tr(Y_t^T B) Z_t^T, i.e. our W = Z^T.  We do not assume
this.  We try candidate conventions and select one by the EXACT Brent check over Q:
  tier 1: "C as given" (U,V,W) = (X,Y,Z)  and  "C transposed" (X,Y,Z^T)
  tier 2 (only if tier 1 has no match): cyclic variants (Y,Z,X^T), (Z,X,Y^T)
Candidates with the wrong shapes are skipped. Exactly one candidate in the first
tier that has any match must pass; otherwise we fail. On square formats the
cyclic variants also pass by the tensor's cyclic symmetry, so they are only a
fallback.

Exit codes: 0 ok; 1 parse/convention/check failure; 3 not reducible mod 2.
"""

import argparse
import bz2
import hashlib
import json
import os
import re
import sys
import urllib.request
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import scheme_io  # noqa: E402

BASE_URL = "https://fmm.univ-lille.fr/"
EXIT_FAIL, EXIT_NOT_MOD2 = 1, 3


class ImportError_(Exception):
    pass


class NotReducible(Exception):
    pass


# ---------------------------------------------------------------- parsing

TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z_0-9]*)|(:=|[-+*/()\[\],:;.^]))")


def tokenize(text):
    toks, pos = [], 0
    text = text.rstrip()
    while pos < len(text):
        mt = TOKEN.match(text, pos)
        if not mt or mt.end() == pos:
            raise ImportError_(f"unexpected character {text[pos]!r} at offset {pos}")
        num, name, op = mt.groups()
        toks.append(("num", int(num)) if num else ("name", name) if name else ("op", op))
        pos = mt.end()
    return toks


class Parser:
    def __init__(self, toks, params=None):
        self.t, self.i, self.params = toks, 0, params or {}

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ("eof", None)

    def take(self, kind=None, val=None):
        tok = self.peek()
        if (kind and tok[0] != kind) or (val is not None and tok[1] != val):
            raise ImportError_(f"expected {val or kind}, got {tok[1]!r} at token {self.i}")
        self.i += 1
        return tok

    # expr := term (('+'|'-') term)* ; term := unary (('*'|'/') unary)*
    def expr(self):
        v = self.term()
        while self.peek() in (("op", "+"), ("op", "-")):
            v = v + self.term() if self.take()[1] == "+" else v - self.term()
        return v

    def term(self):
        v = self.unary()
        while self.peek() in (("op", "*"), ("op", "/")):
            if self.take()[1] == "*":
                v = v * self.unary()
            else:
                d = self.unary()
                if d == 0:
                    raise ImportError_("division by zero in coefficient")
                v = v / d
        return v

    def unary(self):
        if self.peek() == ("op", "-"):
            self.take()
            return -self.unary()
        if self.peek() == ("op", "+"):
            self.take()
            return self.unary()
        return self.atom()

    def atom(self):
        kind, val = self.peek()
        if kind == "num":
            self.take()
            return Fraction(val)
        if kind == "name":
            self.take()
            if val not in self.params:
                raise ImportError_(f"parametric scheme: coefficient uses symbol {val!r} "
                                   f"(substitute a value with --param {val}=VALUE)")
            return self.params[val]
        if (kind, val) == ("op", "("):
            self.take()
            v = self.expr()
            self.take("op", ")")
            return v
        raise ImportError_(f"unexpected token {val!r} in coefficient")

    def int_lit(self):
        return self.take("num")[1]

    def matrix(self):
        """Matrix(r, c, [[e,..],..]) -> (r, c, rows of Fractions)."""
        self.take("name", "Matrix")
        self.take("op", "(")
        r = self.int_lit()
        self.take("op", ",")
        c = self.int_lit()
        self.take("op", ",")
        rows = self.list_of(lambda: self.list_of(self.expr))
        self.take("op", ")")
        if len(rows) != r or any(len(row) != c for row in rows):
            raise ImportError_(f"Matrix({r}, {c}, ...) has ragged/mismatched entries")
        return r, c, rows

    def list_of(self, item):
        self.take("op", "[")
        out = []
        if self.peek() != ("op", "]"):
            out.append(item())
            while self.peek() == ("op", ","):
                self.take()
                out.append(item())
        self.take("op", "]")
        return out

    def triad(self):
        self.take("name", "Triad")
        self.take("op", "(")
        mats = self.list_of(self.matrix)
        self.take("op", ")")
        if len(mats) != 3:
            raise ImportError_(f"Triad with {len(mats)} matrices")
        return mats

    def triad_set(self):
        self.take("name", "TriadSet")
        self.take("op", "(")
        triads = self.list_of(self.triad)
        self.take("op", ")")
        return triads


DECL = re.compile(r"^\s*([ABC])\s*:=\s*Matrix\(\s*(\d+)\s*,\s*(\d+)\s*,")


def parse_maple(text, params=None):
    """Return ({'A': (r,c), 'B': .., 'C': ..}, [ [(r,c,rows)]*3 ... ])."""
    decl, tensor = {}, None
    for line in text.splitlines():
        md = DECL.match(line)
        if md:
            decl[md.group(1)] = (int(md.group(2)), int(md.group(3)))
        s = line.lstrip()
        if s.startswith("Tensor") and ":=" in s:
            if tensor is not None:
                raise ImportError_("more than one Tensor:= statement")
            body = s.split(":=", 1)[1].strip()
            body = body[:-1] if body.endswith((":", ";")) else body
            p = Parser(tokenize(body), params)
            tensor = p.triad_set()
            if p.peek()[0] != "eof":
                raise ImportError_(f"trailing tokens after TriadSet: {p.peek()}")
    if set(decl) != {"A", "B", "C"}:
        raise ImportError_(f"missing A/B/C declarations (found {sorted(decl)})")
    if not tensor:
        raise ImportError_("no Tensor:=TriadSet([...]) statement found")
    return decl, tensor


# ------------------------------------------------------------ conventions

def T(M):
    return [list(r) for r in zip(*M)]


TIER1 = [("C as given: (U,V,W)=(X,Y,Z)", lambda X, Y, Z: (X, Y, Z)),
         ("C transposed: (U,V,W)=(X,Y,Z^T)", lambda X, Y, Z: (X, Y, T(Z)))]
TIER2 = [("cyclic-1: (U,V,W)=(Y,Z,X^T)", lambda X, Y, Z: (Y, Z, T(X))),
         ("cyclic-2: (U,V,W)=(Z,X,Y^T)", lambda X, Y, Z: (Z, X, T(Y)))]


def detect_convention(triads, n, m, p):
    """Return (name, terms over Fraction, report dict). Raises ImportError_."""
    report = {}
    for tier in (TIER1, TIER2):
        passing = []
        for name, f in tier:
            terms = []
            for (_, _, X), (_, _, Y), (_, _, Z) in triads:
                U, V, W = f(X, Y, Z)
                terms.append({"U": U, "V": V, "W": W})
            if not scheme_io.shape_ok(terms, n, m, p):
                report[name] = "shape mismatch"
                continue
            bad = scheme_io.brent_failures(terms, n, m, p, limit=1)
            report[name] = "PASS" if not bad else f"fail (first: {bad[0]})"
            if not bad:
                passing.append((name, terms))
        if len(passing) > 1:
            raise ImportError_(f"ambiguous convention, several pass: {[x[0] for x in passing]}")
        if passing:
            return passing[0][0], passing[0][1], report
    raise ImportError_(f"no convention satisfies the exact Brent equations: {report}")


# ------------------------------------------------------------- reductions

def reduce_mod2(terms):
    """Fractions -> 0/1 lists. Raises NotReducible on an even denominator."""
    evens = sorted({str(x) for t in terms for M in t.values() for row in M for x in row
                    if x.denominator % 2 == 0}, key=lambda s: (len(s), s))
    if evens:
        raise NotReducible(f"even denominators in coefficients: {evens[:6]}")
    # b odd => b^{-1} = 1 (mod 2), so a/b = a (mod 2).
    return [{k: [[x.numerator % 2 for x in row] for row in M] for k, M in t.items()}
            for t in terms]


def all_integer(terms):
    return all(x.denominator == 1 for t in terms for M in t.values() for row in M for x in row)


def to_int(terms):
    return [{k: [[int(x) for x in row] for row in M] for k, M in t.items()} for t in terms]


# ------------------------------------------------------------------- main

def fetch(fmt, cache):
    name = f"{fmt}_tensor.mpl.bz2"
    url = BASE_URL + name
    path = Path(cache) / name if cache else None
    if path and path.exists():
        raw = path.read_bytes()
    else:
        with urllib.request.urlopen(url, timeout=60) as r:
            raw = r.read()
        if path:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    return url, raw


def convert(text, n, m, p, params=None):
    """Parse + exact check. Returns (convention, Fraction terms, report)."""
    decl, triads = parse_maple(text, params)
    want = {"A": (n, m), "B": (m, p), "C": (p, n)}
    if decl != want:
        raise ImportError_(f"declared shapes {decl} do not match format {n}x{m}x{p} "
                           f"(expected {want})")
    for t, mats in enumerate(triads):
        for (r, c, _), (er, ec) in zip(mats, (want["A"], want["B"], want["C"])):
            if (r, c) != (er, ec):
                raise ImportError_(f"triad {t}: matrix {r}x{c}, expected {er}x{ec}")
    return detect_convention(triads, n, m, p)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("format", help="e.g. 4x4x5")
    ap.add_argument("--out", required=True, help="F2 JSON output")
    ap.add_argument("--out-int", help="also write the exact Int scheme (only if all integer)")
    ap.add_argument("--cache", help="directory to cache/read the .mpl.bz2 download")
    ap.add_argument("--file", help="read this local .mpl or .mpl.bz2 instead of downloading")
    ap.add_argument("--param", action="append", default=[],
                    help="substitute a symbol, e.g. l=1 (for parametric families)")
    a = ap.parse_args(argv)

    if not re.fullmatch(r"\d+x\d+x\d+", a.format):
        ap.error("format must look like NxMxP")
    n, m, p = map(int, a.format.split("x"))
    params = {}
    for s in a.param:
        k, _, v = s.partition("=")
        try:
            params[k] = Fraction(v)
        except (ValueError, ZeroDivisionError):
            ap.error(f"bad --param {s!r}")

    try:
        if a.file:
            raw, url = Path(a.file).read_bytes(), "file://" + os.path.abspath(a.file)
        else:
            url, raw = fetch(a.format, a.cache)
        sha = hashlib.sha256(raw).hexdigest()
        text = (bz2.decompress(raw) if raw[:3] == b"BZh" else raw).decode("ascii")
        conv, terms, report = convert(text, n, m, p, params)
    except (ImportError_, UnicodeDecodeError, OSError) as e:
        print(f"FAIL {a.format}: {e}", file=sys.stderr)
        return EXIT_FAIL
    r = len(terms)
    print(f"{a.format}: rank {r}, sha256 {sha}")
    for name, res in report.items():
        print(f"  convention {name}: {res}")
    print(f"  exact Brent check over Q: PASS ({(n*m*p)**2} equations), convention: {conv}")

    integral = all_integer(terms)
    meta = {"source": url, "sha256": sha, "convention": conv, "rank": r,
            "tool": "import_fmm.py", "exact_check": "Q, 0 failures"}
    if params:
        meta["params"] = {k: str(v) for k, v in params.items()}
    if a.out_int:
        if not integral:
            print("  --out-int skipped: scheme has non-integer coefficients")
        else:
            iterms = to_int(terms)
            assert scheme_io.brent_failures(iterms, n, m, p) == []
            scheme_io.dump({"format": [n, m, p], "rank": r, "ring": "Z",
                            "meta": dict(meta, ring="Z"), "terms": iterms}, a.out_int)
            print(f"  wrote Int scheme {a.out_int}")

    try:
        f2 = reduce_mod2(terms)
    except NotReducible as e:
        print(f"  not reducible mod 2: {e}")
        return EXIT_NOT_MOD2
    bad = scheme_io.brent_failures(f2, n, m, p, modulus=2)
    if bad:
        print(f"FAIL {a.format}: F2 reduction fails {len(bad)} Brent equations", file=sys.stderr)
        return EXIT_FAIL
    print("  reduced mod 2 from " + ("Z" if integral else "Q") + "; F2 Brent check: 0 failures")
    meta.update(ring="F2", reduced_from="Z" if integral else "Q")
    scheme_io.dump({"format": [n, m, p], "rank": r, "ring": "F2", "meta": meta,
                    "terms": f2}, a.out)
    print(f"  wrote {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
