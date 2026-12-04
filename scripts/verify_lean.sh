#!/usr/bin/env bash
set -euo pipefail

# Ground-truth Lean 4 verification gate for schneewolf-labs/math.
# Uses Python 3 to schedule at most four independent module builds.
# Policy: no admitted proofs, declared axioms, or native/foreign proof shortcuts.
# All modules are built; headline theorem dependencies are checked in one Lean run.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH or ~/.elan/bin." >&2
  echo "Install Lean 4 via elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

# Every Lean module in the library, including files not imported by SchneewolfMath.lean.
MODULES=(SchneewolfMath)
while IFS= read -r f; do
  m="${f%.lean}"
  MODULES+=("${m//\//.}")
done < <(find SchneewolfMath -name '*.lean' -type f | LC_ALL=C sort)

echo "==> Running lake build (${#MODULES[@]} modules)..."
# Build imports first and schedule at most four module compiler processes.
# The final Lake invocation also checks the library target; its modules are cached.
python3 scripts/build_lean.py --jobs 4
lake build "${MODULES[@]}"

echo "==> Checking source policy and explicit headline coverage..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
CHECK_FILE="$TMP_DIR/AxiomCheck.lean"
python3 scripts/check_lean_sources.py --emit "$CHECK_FILE"

# Coverage argument (for this repository's source-policy proof mechanisms): a
# non-standard axiom dependency originates in an axiom declaration, an admitted
# proof, or a native/foreign proof shortcut. The whole-library source scan rejects
# axiom/sorry/admit/native_decide/ofReduceBool/implemented_by/extern. The cheap
# linear environment census additionally rejects generated local axiom declarations.
# Each real result (explicitly listed in axiom_headlines.txt, including every
# locally named theorem in claims) then has its transitive dependencies collected
# and restricted to propext/Classical.choice/Quot.sound. Thus the same forbidden
# axiom mechanisms and all claimed results remain covered, without recursively
# traversing shared proof DAGs once for each of millions of implementation constants.
# This source policy is not a sandbox for adversarial metaprograms or dependencies.
echo "==> Checking headline axioms in the kernel environment..."
if ! lake env lean "$CHECK_FILE"; then
  echo "ERROR: kernel-level axiom check failed!" >&2
  exit 1
fi

echo "OK: lake build passed with zero sorry/admit and no custom or non-standard axioms."
