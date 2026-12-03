#!/usr/bin/env bash
set -euo pipefail

# Ground-truth Lean 4 verification gate for schneewolf-labs/math.
# Uses Python 3 to schedule at most four independent module builds.
# Fails if:
#   1. lake is not installed
#   2. `lake build` fails (the library plus every module file under SchneewolfMath/)
#   3. Any Lean source file under SchneewolfMath/ contains `sorry` or `admit`
#      (textual check; this is conservative and also trips on comments)
#   4. Any Lean source declares an axiom (textual check, comments stripped;
#      catches modifiers/attributes such as `private axiom`, `@[simp] axiom`)
#   5. Kernel-level check: after importing every SchneewolfMath module, any
#      constant declared in a SchneewolfMath module is an axiom, or depends on
#      an axiom other than propext / Classical.choice / Quot.sound
#      (this catches sorryAx, Lean.ofReduceBool from native_decide, etc.)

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

echo "==> Checking for sorry / admit..."
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)' SchneewolfMath.lean SchneewolfMath/; then
  echo "ERROR: Found sorry/admit in Lean sources!" >&2
  exit 1
fi

echo "==> Checking for custom axiom declarations (source scan)..."
# Strip `--` line comments and (nested) `/- ... -/` block comments, including
# docstrings, then look for a declaration whose keyword is `axiom`, optionally
# preceded by attributes and modifiers.
strip_comments() {
  awk '
    FNR == 1 { depth = 0 }
    {
      line = $0; out = ""; i = 1; n = length(line)
      while (i <= n) {
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2 }
          else if (two == "-/") { depth--; i += 2 }
          else { i++ }
        } else {
          if (two == "/-") { depth++; i += 2 }
          else if (two == "--") { break }
          else { out = out substr(line, i, 1); i++ }
        }
      }
      print FILENAME ":" FNR ":" out
    }
  ' "$@"
}
AXIOM_RE=':[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|noncomputable|unsafe|partial|nonrec)[[:space:]]+)*axiom([[:space:]]|$)'
mapfile -t LEAN_FILES < <(find SchneewolfMath.lean SchneewolfMath -name '*.lean' -type f | LC_ALL=C sort)
if strip_comments "${LEAN_FILES[@]}" | grep -E "^[^:]*:[0-9]+${AXIOM_RE}"; then
  echo "ERROR: Found custom axiom declaration in Lean sources!" >&2
  exit 1
fi

echo "==> Checking axioms in the kernel environment..."
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT
CHECK_FILE="$TMP_DIR/AxiomCheck.lean"
{
  echo "import Lean"
  for m in "${MODULES[@]}"; do echo "import $m"; done
  cat <<'EOF'

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut customAx : Array Name := #[]
  let mut nonstd : Array MessageData := #[]
  let mut n := 0
  for (c, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`SchneewolfMath).isPrefixOf mod do continue
    n := n + 1
    if info matches .axiomInfo _ then customAx := customAx.push c
    -- Unsafe constants (e.g. compiler `_cstage` auxiliaries, which mention
    -- `lcProof`) cannot be referenced by safe declarations, so skip them here.
    if info.isUnsafe then continue
    let axs ← collectAxioms c
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do
      nonstd := nonstd.push m!"{c} ({mod}) depends on {extra.toList}"
  logInfo m!"checked {n} constants from SchneewolfMath modules"
  unless customAx.isEmpty do
    logError m!"custom axioms declared: {customAx.toList}"
  unless nonstd.isEmpty do
    logError m!"non-standard axiom dependencies:\n{MessageData.joinSep nonstd.toList "\n"}"
EOF
} > "$CHECK_FILE"
if ! lake env lean "$CHECK_FILE"; then
  echo "ERROR: kernel-level axiom check failed!" >&2
  exit 1
fi

echo "OK: lake build passed with zero sorry/admit and no custom or non-standard axioms."
