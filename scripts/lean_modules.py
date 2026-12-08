"""Shared source inventory and the exact GitHub-hosted CI build boundary."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CI_ROOT = "SchneewolfMath"
FULL_ROOT = "SchneewolfMathBB4"
BB4_MODULE = "SchneewolfMath.BusyBeaver.BB4"
W33_OFFLINE_MODULES = {
    "SchneewolfMath.Sat.Certificates.W33",
    "SchneewolfMath.Sat.VdW3Upper",
    "SchneewolfMath.Sat.VdW3",
}
W33_CHUNKS = "SchneewolfMath.Sat.W33Chunks"
GRACEFUL_OFFLINE_MODULES = {
    "SchneewolfMath.Graceful.Certificates9",
    "SchneewolfMath.Graceful.Small",
}
GRACEFUL_CHUNKS = "SchneewolfMath.Graceful.Chunks9"


def source_files():
    return [*sorted(ROOT.glob("SchneewolfMath*.lean")),
            *sorted((ROOT / "SchneewolfMath").rglob("*.lean"))]


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def full_only(name):
    return (name in {FULL_ROOT, BB4_MODULE} or name.startswith(BB4_MODULE + ".")
            or name in W33_OFFLINE_MODULES or name.startswith(W33_CHUNKS + ".")
            or name in GRACEFUL_OFFLINE_MODULES or name.startswith(GRACEFUL_CHUNKS + "."))


def local_modules(ci=False):
    sources = {module_name(path): path for path in source_files()}
    deps = {}
    for name, path in sources.items():
        if ci and full_only(name):
            continue
        # All repository imports are ordinary single-line Lean 4.19 imports.
        imports = re.findall(r"^import\s+([^\n]+)", path.read_text(), re.MULTILINE)
        deps[name] = {m for line in imports for m in line.split("--", 1)[0].split() if m in sources}
        if ci and (excluded := {m for m in deps[name] if full_only(m)}):
            raise ValueError(f"CI module {name} imports full-only modules: {sorted(excluded)}")
    return deps
