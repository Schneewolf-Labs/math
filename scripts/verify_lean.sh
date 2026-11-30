#!/usr/bin/env bash
set -euo pipefail

# Ground-truth Lean 4 verification gate for schneewolf-labs/math.
# Fails if:
#   1. lake is not installed
#   2. `lake build` fails
#   3. Any Lean source file under SchneewolfMath/ contains `sorry`, `admit`, or custom `axiom`

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="$HOME/.elan/bin:$PATH"

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH or ~/.elan/bin." >&2
  echo "Install Lean 4 via elan: curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

echo "==> Running lake build..."
lake build

echo "==> Checking for sorry / admit..."
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)' SchneewolfMath.lean SchneewolfMath/; then
  echo "ERROR: Found sorry/admit in Lean sources!" >&2
  exit 1
fi

echo "==> Checking for custom axiom declarations..."
if grep -rnE '^[[:space:]]*axiom[[:space:]]+' SchneewolfMath.lean SchneewolfMath/; then
  echo "ERROR: Found custom axiom declaration in Lean sources!" >&2
  exit 1
fi

echo "OK: lake build passed with zero sorry/admit and no custom axioms."
