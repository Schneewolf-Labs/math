#!/usr/bin/env bash
set -euo pipefail

# Ground-truth Lean 4 verification gate for schneewolf-labs/math.
# Uses Python 3 to schedule at most four independent module builds.
# Policy: no admitted proofs, declared axioms, or native/foreign proof shortcuts.
# Default: all modules and headlines, including bb4 (offline / large machine).
# --ci: skip exhaustive BB4, W(3,3), and graceful n=9 certificate/assembly; scan ALL sources.

MODE=full
MODE_ARGS=()
BUILD_JOBS=4
TARGET=SchneewolfMathBB4
case "${1:-}" in
  "") ;;
  --ci) MODE=ci; MODE_ARGS=(--ci); TARGET=SchneewolfMath; BUILD_JOBS=2 ;;
  --help|-h)
    echo "Usage: $0 [--ci]"
    echo "Default: full offline gate including bb4. --ci: exclude exhaustive BB4, W(3,3), and graceful n=9 certificate/assembly."
    exit 0 ;;
  *) echo "ERROR: unknown argument: $1" >&2; exit 2 ;;
esac
if (( $# > 1 )); then
  echo "ERROR: expected at most one argument (see --help)." >&2
  exit 2
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH or ~/.elan/bin." >&2
  echo "Install Lean 4 via elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

echo "==> Running lake build ($MODE gate, $TARGET)..."
# Build imports first. CI uses two compiler processes to leave memory headroom
# while evaluating the graceful-tree certificate chunks on hosted runners.
# Include unimported modules in the selected scope, too. The final Lake invocation
# checks the selected library target; all of its modules are already cached.
python3 scripts/build_lean.py --jobs "$BUILD_JOBS" "${MODE_ARGS[@]}"
lake build "$TARGET"

echo "==> Checking source policy and explicit headline coverage..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
CHECK_FILE="$TMP_DIR/AxiomCheck.lean"
python3 scripts/check_lean_sources.py "${MODE_ARGS[@]}" --emit "$CHECK_FILE"

# Coverage argument (for this repository's source-policy proof mechanisms): a
# non-standard axiom dependency originates in an axiom declaration, an admitted
# proof, or a native/foreign proof shortcut. The whole-library source scan rejects
# axiom/sorry/admit/native_decide/ofReduceBool/implemented_by/extern. The cheap
# linear environment census additionally rejects generated local axiom declarations.
# Each full-gate result (listed in axiom_headlines.txt, including every locally
# named theorem in claims) has its transitive dependencies collected
# and restricted to propext/Classical.choice/Quot.sound. Thus the same forbidden
# axiom mechanisms and all claimed results remain covered, without recursively
# traversing shared proof DAGs once for each of millions of implementation constants.
# This source policy is not a sandbox for adversarial metaprograms or dependencies.
# CI uses axiom_headlines_ci.txt, required to be exactly the full list minus explicit offline headlines.
echo "==> Checking headline axioms in the kernel environment..."
if ! lake env lean "$CHECK_FILE"; then
  echo "ERROR: kernel-level axiom check failed!" >&2
  exit 1
fi

if [[ "$MODE" == ci ]]; then
  echo "OK: CI build and headline axiom check passed; ALL sources passed policy scan."
  echo "CI excludes exhaustive BB4, W(3,3), and graceful n=9 certificate/assembly audits; run $0 for the full gate."
else
  echo "OK: lake build passed with zero sorry/admit and no custom or non-standard axioms."
fi
