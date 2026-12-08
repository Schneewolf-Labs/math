# Claims

One file per claim or tightly-coupled claim family (`c1-<short-name>.md`).

Each claim file should record:
- **Status:** `conjectured` | `tested` | `informal` | `lean-verified` | `refuted` | `open`
- **Dependencies:** which other claims it relies on
- **Statement:** informal + Lean signature (once formalized)
- **Evidence:** computational script output, counterexample, or `lake build` + `#print axioms` output
