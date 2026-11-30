# C2: Local divisibility of f(n) = n³ + n + 1

**Statement.** For all integers n:
1. f(n) is odd, and 5 ∤ f(n), 7 ∤ f(n).
2. 3 ∣ f(n) ⇔ n ≡ 1 (mod 3).
3. 9 ∣ f(n) ⇔ n ≡ 7 (mod 9).

- **Status:** `informal`. f(n) mod m depends only on n mod m, so each part is a check over finitely many residues
  (f mod 5 takes the values 1,3,1,1,4; f mod 7 takes 1,3,4,3,6,5,6; f mod 9 vanishes only at n ≡ 7).
- **Evidence:** `scripts/verify.py` section 5 (a)–(d), all PASS for n ≤ 5000. The script also found
  27 ∣ f ⇔ n ≡ 7 (mod 27) and 81 ∣ f ⇔ n ≡ 61 (mod 81), which is Hensel lifting of the simple root mod 3 (f′(1) = 4).
- **Lean target:** statements over `ZMod m`, closed by `decide`. Not started.
