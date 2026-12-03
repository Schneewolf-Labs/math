# C2: BB(3) = 21, kernel-only (next target)

- **Status:** `conjectured` (as a Lean target; the value itself is established in the literature)
- **Statement.** `(∃ M : Machine 3, HaltsIn M 21) ∧ ∀ (M : Machine 3) k, HaltsIn M k → k ≤ 21`.
- **Done so far:** the witness half is `champ3_halts : HaltsIn champ3 21` (`1RB1RZ_1LB0RC_1LC1LA`), and the deciders in `Deciders.lean` are generic in n.
- **Missing:** enumerating 3-state machines. Brute force is 25⁶ ≈ 2.4·10⁸, so it needs tree normal form (TNF) enumeration with a proof of completeness, and possibly stronger deciders for the 3-state holdouts (bouncers).
