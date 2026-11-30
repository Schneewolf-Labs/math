# NOTES — odd composite = p + 2k²

## 2026-11-30 — computational falsification
- Claim: every odd composite n can be written as n = p + 2k², p prime, k ≥ 1.
- `scripts/verify.py 1000000`: checked all 421,502 odd composites in [9, 10^6] (0.2 s).
- **REFUTED.** Exactly two counterexamples up to 10^6: **5777 = 53·109** and **5993 = 13·461**.
  The script prints the full k-table (every n − 2k² factored) for each one, so it can be checked by hand.
- This is Goldbach's "other conjecture" (1752). 5777 and 5993 are its known counterexamples,
  found by M. A. Stern and students in 1856 (from memory; source not re-checked this session).
  The primes not of this form are the "Stern primes" — a separate thing, not counterexamples here.
- Edge note: allowing k = 0 changes nothing for composites (n − 0 = n is not prime).
- Next: Lean statement of the negation, closed by `decide`/`native_decide`-free computation
  (avoid `native_decide`: it adds the `Lean.ofReduceBool` axiom).
