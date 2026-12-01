namespace SchneewolfMath.MatMul

/-!
# Bilinear matrix-multiplication schemes and a kernel-checkable Brent checker

A *scheme* of format `⟨n, m, p⟩` and rank `r` is a list of `r` triples
`(U_t, V_t, W_t)` of integer coefficient matrices, with `U_t : n × m`,
`V_t : m × p` and `W_t : n × p`. It computes `C = A · B` (`A : n × m`,
`B : m × p`) by

    M_t     = (Σ_{i,k} U_t[i][k] · A[i][k]) · (Σ_{k,j} V_t[k][j] · B[k][j])
    C[i][j] = Σ_t W_t[i][j] · M_t

(`runScheme`). Expanding, `C[i'][j'] = Σ_{i,k,k',j} A[i][k] B[k'][j] T(i,k,k',j,i',j')`
with `T = Σ_t U_t[i][k] V_t[k'][j] W_t[i'][j']`, so the scheme is correct for all
`A`, `B` iff the **Brent equations** hold:

    Σ_t U_t[i][k] · V_t[k'][j] · W_t[i'][j'] = [k = k' ∧ i = i' ∧ j = j']

for all `i, i' < n`, `k, k' < m`, `j, j' < p`. Note `W` is indexed like `C`
(not transposed, unlike the cyclic-symmetric convention used in some papers).

Contents:
* `Matrix`, `finSum`, `matMul`: the naive definitions the theorems are about.
* `Scheme`, `runScheme`: schemes stored as nested `List Int` (row-major).
* `checkBrent : Scheme → Bool`: structural recursion only, so the kernel can
  evaluate it with `decide`. For large schemes use `decide +kernel`, which skips
  the elaborator's pre-check (Strassen², ⟨4,4,4⟩ rank 49, takes ~40 s that way;
  plain `decide` hits the heartbeat limit). Neither uses `native_decide`.
* `checkBrent_sound`: `checkBrent s = true → runScheme s A B = matMul A B`
  for all integer matrices `A`, `B`.
* `strassen`, `strassen_correct`, and a negative check `strassenBad_rejected`.
* A mod-`q` variant (`checkBrentMod`, `checkBrentMod_sound`): the scheme is
  then correct entrywise modulo `q` (for `q = 2`, an `F₂` scheme).
-/

/-! ## Matrices and the naive product -/

/-- An `r × c` integer matrix. -/
def Matrix (r c : Nat) : Type := Fin r → Fin c → Int

/-- `finSum n f = f 0 + f 1 + ... + f (n-1)`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Naive matrix product: `(A · B)[i][j] = Σ_k A[i][k] · B[k][j]`. -/
def matMul {n m p : Nat} (A : Matrix n m) (B : Matrix m p) : Matrix n p :=
  fun i j => finSum m (fun k => A i k * B k j)

/-! ## Schemes -/

/-- Coefficient lookup in a row-major `List (List Int)`; missing entries are 0. -/
def coeff (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

/-- One bilinear product `M_t` together with where it is added. -/
structure Term where
  U : List (List Int)  -- n × m, coefficients of A
  V : List (List Int)  -- m × p, coefficients of B
  W : List (List Int)  -- n × p, coefficient of M_t in C

/-- A bilinear scheme of format `⟨n, m, p⟩`; its rank is `terms.length`. -/
structure Scheme where
  n : Nat
  m : Nat
  p : Nat
  terms : List Term

/-- `sumList l f = Σ_{a ∈ l} f a` (in list order). -/
def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + sumList l f

/-- `Σ_{i,k} M[i][k] · A[i][k]` for a coefficient matrix `M`. -/
def linComb {r c : Nat} (M : List (List Int)) (A : Matrix r c) : Int :=
  finSum r (fun i => finSum c (fun k => coeff M i k * A i k))

/-- The product `M_t` of one term. -/
def Term.product {n m p : Nat} (t : Term) (A : Matrix n m) (B : Matrix m p) : Int :=
  linComb t.U A * linComb t.V B

/-- Run the scheme: `C[i][j] = Σ_t W_t[i][j] · M_t`. -/
def runScheme (s : Scheme) (A : Matrix s.n s.m) (B : Matrix s.m s.p) : Matrix s.n s.p :=
  fun i j => sumList s.terms (fun t => coeff t.W i j * t.product A B)

/-! ## The checker (structural recursion only) -/

/-- `allBelow n f = f 0 && ... && f (n-1)`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allBelow n f && f n

theorem allBelow_sound : ∀ (n : Nat) (f : Nat → Bool), allBelow n f = true →
    ∀ i, i < n → f i = true := by
  intro n f
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin; exact h.2
    · exact ih h.1 i (by omega)

/-- `T(i,k,k',j,i',j') = Σ_t U_t[i][k] · V_t[k'][j] · W_t[i'][j']`. -/
def brentSum (ts : List Term) (i k k' j i' j' : Nat) : Int :=
  sumList ts (fun t => coeff t.U i k * coeff t.V k' j * coeff t.W i' j')

/-- Right-hand side of the Brent equations. -/
def brentRhs (i k k' j i' j' : Nat) : Int :=
  if k = k' ∧ i = i' ∧ j = j' then 1 else 0

/-- `pred` holds at every index tuple `i, i' < n`, `k, k' < m`, `j, j' < p`. -/
def forallIdx (n m p : Nat) (pred : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  allBelow n fun i => allBelow m fun k => allBelow m fun k' =>
  allBelow p fun j => allBelow n fun i' => allBelow p fun j' => pred i k k' j i' j'

theorem forallIdx_sound {n m p : Nat} {pred : Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : forallIdx n m p pred = true) (i : Fin n) (k k' : Fin m) (j : Fin p)
    (i' : Fin n) (j' : Fin p) : pred i k k' j i' j' = true :=
  allBelow_sound _ _ (allBelow_sound _ _ (allBelow_sound _ _ (allBelow_sound _ _
    (allBelow_sound _ _ (allBelow_sound _ _ h i i.2) k k.2) k' k'.2) j j.2) i' i'.2) j' j'.2

/-- A coefficient matrix has exactly `r` rows of exactly `c` entries. -/
def shapeOK (r c : Nat) (M : List (List Int)) : Bool :=
  M.length == r && M.all (fun row => row.length == c)

/-- Every term has the declared shape. Not needed for soundness (missing
entries read as 0), but it rejects malformed input. -/
def Scheme.shapeOK (s : Scheme) : Bool :=
  s.terms.all fun t =>
    MatMul.shapeOK s.n s.m t.U && MatMul.shapeOK s.m s.p t.V && MatMul.shapeOK s.n s.p t.W

/-- Decide the Brent equations (over `Int`, exactly) plus the shape check. -/
def checkBrent (s : Scheme) : Bool :=
  s.shapeOK && forallIdx s.n s.m s.p
    (fun i k k' j i' j' => brentSum s.terms i k k' j i' j' == brentRhs i k k' j i' j')

/-- Brent equations modulo `q` (for `q = 2`: the scheme is valid over `F₂`). -/
def checkBrentMod (q : Int) (s : Scheme) : Bool :=
  s.shapeOK && forallIdx s.n s.m s.p
    (fun i k k' j i' j' => (brentSum s.terms i k k' j i' j' - brentRhs i k k' j i' j') % q == 0)

/-! ## Sum lemmas -/

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  have : f = g := funext h
  rw [this]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    simp only [Int.add_assoc, Int.add_left_comm]

theorem finSum_sub (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem mul_finSum (n : Nat) (c : Int) (f : Fin n → Int) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [Int.mul_add, ih]

theorem finSum_mul (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [Int.mul_comm, mul_finSum]
  exact finSum_congr (fun i => Int.mul_comm _ _)

/-- Kronecker-delta collapse. -/
theorem finSum_ite_eq (n : Nat) (i₀ : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact i₀.elim0
  | succ n ih =>
    simp only [finSum]
    by_cases h : i₀ = Fin.last n
    · subst h
      rw [if_pos rfl]
      have : finSum n (fun i => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero n
        · intro i
          rw [if_neg (Fin.ne_of_lt (Fin.castSucc_lt_last i))]
      rw [this, Int.zero_add]
    · have hlt : i₀.val < n := by
        have := i₀.2
        have : i₀.val ≠ n := fun e => h (Fin.ext e)
        omega
      have hne : Fin.last n ≠ i₀ := fun e => h e.symm
      rw [if_neg hne, Int.add_zero]
      have key := ih ⟨i₀.val, hlt⟩ (fun i => f i.castSucc)
      have hc : (⟨i₀.val, hlt⟩ : Fin n).castSucc = i₀ := Fin.ext rfl
      rw [hc] at key
      rw [← key]
      apply finSum_congr
      intro i
      have : (i.castSucc = i₀) ↔ (i = ⟨i₀.val, hlt⟩) := by
        constructor
        · intro e; apply Fin.ext; have := congrArg Fin.val e; exact this
        · intro e; subst e; exact hc
      by_cases hi : i = ⟨i₀.val, hlt⟩
      · rw [if_pos (this.mpr hi), if_pos hi]
      · rw [if_neg (fun e => hi (this.mp e)), if_neg hi]

/-- Pull a condition that does not depend on the summation index out of a sum. -/
theorem finSum_ite_out (n : Nat) (c : Prop) [Decidable c] (f : Fin n → Int) :
    finSum n (fun i => if c then f i else 0) = if c then finSum n f else 0 := by
  by_cases h : c
  · simp only [h, if_true]
  · simp only [h, if_false]; exact finSum_zero n

theorem sumList_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumList l (fun a => c * f a) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih =>
    simp only [sumList, ih, Int.mul_add]

theorem sumList_finSum {α : Type} (l : List α) (n : Nat) (f : α → Fin n → Int) :
    sumList l (fun a => finSum n (f a)) = finSum n (fun i => sumList l (fun a => f a i)) := by
  induction l with
  | nil => simp only [sumList]; exact (finSum_zero n).symm
  | cons a l ih =>
    simp only [sumList]
    rw [ih, finSum_add]

theorem sumList_congr {α : Type} (l : List α) {f g : α → Int} (h : ∀ a, f a = g a) :
    sumList l f = sumList l g := by
  have : f = g := funext h
  rw [this]

theorem finSum_dvd {n : Nat} (q : Int) (f : Fin n → Int) (h : ∀ i, q ∣ f i) :
    q ∣ finSum n f := by
  induction n with
  | zero => exact Int.dvd_zero q
  | succ n ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h _)) (h _)

/-! ## Soundness -/

/-- Shorthand for a quadruple sum `Σ_{i<n} Σ_{k<m} Σ_{k'<m} Σ_{j<p}`. -/
def sum4 (n m p : Nat) (f : Fin n → Fin m → Fin m → Fin p → Int) : Int :=
  finSum n fun i => finSum m fun k => finSum m fun k' => finSum p fun j => f i k k' j

theorem sum4_congr {n m p : Nat} {f g : Fin n → Fin m → Fin m → Fin p → Int}
    (h : ∀ i k k' j, f i k k' j = g i k k' j) : sum4 n m p f = sum4 n m p g := by
  unfold sum4
  exact finSum_congr fun i => finSum_congr fun k => finSum_congr fun k' =>
    finSum_congr fun j => h i k k' j

theorem prod_expand (n m p : Nat) (a : Fin n → Fin m → Int) (b : Fin m → Fin p → Int) :
    (finSum n fun i => finSum m fun k => a i k) * (finSum m fun k' => finSum p fun j => b k' j) =
      sum4 n m p (fun i k k' j => a i k * b k' j) := by
  unfold sum4
  rw [finSum_mul]
  refine finSum_congr fun i => ?_
  rw [finSum_mul]
  refine finSum_congr fun k => ?_
  rw [mul_finSum]
  refine finSum_congr fun k' => ?_
  rw [mul_finSum]

theorem mul_sum4 (n m p : Nat) (c : Int) (f : Fin n → Fin m → Fin m → Fin p → Int) :
    c * sum4 n m p f = sum4 n m p (fun i k k' j => c * f i k k' j) := by
  unfold sum4
  rw [mul_finSum]
  refine finSum_congr fun i => ?_
  rw [mul_finSum]
  refine finSum_congr fun k => ?_
  rw [mul_finSum]
  refine finSum_congr fun k' => ?_
  rw [mul_finSum]

theorem sumList_sum4 {α : Type} (l : List α) (n m p : Nat)
    (f : α → Fin n → Fin m → Fin m → Fin p → Int) :
    sumList l (fun a => sum4 n m p (f a)) =
      sum4 n m p (fun i k k' j => sumList l (fun a => f a i k k' j)) := by
  unfold sum4
  rw [sumList_finSum]
  refine finSum_congr fun i => ?_
  rw [sumList_finSum]
  refine finSum_congr fun k => ?_
  rw [sumList_finSum]
  refine finSum_congr fun k' => ?_
  rw [sumList_finSum]

/-- **Expansion.** Every entry of `runScheme s A B` is
`Σ_{i,k,k',j} A[i][k] · B[k'][j] · T(i,k,k',j,i',j')`. No hypothesis on `s`. -/
theorem runScheme_expand (s : Scheme) (A : Matrix s.n s.m) (B : Matrix s.m s.p)
    (i' : Fin s.n) (j' : Fin s.p) :
    runScheme s A B i' j' =
      sum4 s.n s.m s.p (fun i k k' j => A i k * B k' j * brentSum s.terms i k k' j i' j') := by
  unfold runScheme Term.product linComb
  rw [sumList_congr s.terms (fun t => by rw [prod_expand, mul_sum4]), sumList_sum4]
  refine sum4_congr fun i k k' j => ?_
  unfold brentSum
  rw [← sumList_mul]
  refine sumList_congr s.terms fun t => ?_
  -- W·((U·A)·(V·B)) = (A·B)·(U·V·W)
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The naive product in the same quadruple-sum form, with the Kronecker delta. -/
theorem matMul_expand {n m p : Nat} (A : Matrix n m) (B : Matrix m p) (i' : Fin n) (j' : Fin p) :
    matMul A B i' j' =
      sum4 n m p (fun i k k' j => A i k * B k' j * brentRhs i k k' j i' j') := by
  have hpt : ∀ (i : Fin n) (k k' : Fin m) (j : Fin p),
      A i k * B k' j * brentRhs i k k' j i' j' =
        if i = i' then (if k' = k then (if j = j' then A i k * B k' j else 0) else 0) else 0 := by
    intro i k k' j
    unfold brentRhs
    by_cases hc : (k.val = k'.val ∧ i.val = i'.val ∧ j.val = j'.val)
    · obtain ⟨h1, h2, h3⟩ := hc
      rw [if_pos ⟨h1, h2, h3⟩, if_pos (Fin.ext h2), if_pos (Fin.ext h1.symm), if_pos (Fin.ext h3),
        Int.mul_one]
    · rw [if_neg hc, Int.mul_zero]
      by_cases e1 : i = i'
      · rw [if_pos e1]
        by_cases e2 : k' = k
        · rw [if_pos e2]
          have e3 : ¬ j = j' := fun e3 =>
            hc ⟨congrArg Fin.val e2.symm, congrArg Fin.val e1, congrArg Fin.val e3⟩
          rw [if_neg e3]
        · rw [if_neg e2]
      · rw [if_neg e1]
  rw [sum4_congr hpt]
  dsimp only [sum4, matMul]
  simp only [finSum_ite_out, finSum_ite_eq]

/-- **Soundness.** If the checker accepts `s`, the scheme computes the naive
matrix product for *all* integer matrices `A` (`s.n × s.m`) and `B` (`s.m × s.p`). -/
theorem checkBrent_sound (s : Scheme) (h : checkBrent s = true)
    (A : Matrix s.n s.m) (B : Matrix s.m s.p) :
    runScheme s A B = matMul A B := by
  funext i' j'
  rw [runScheme_expand, matMul_expand]
  simp only [checkBrent, Bool.and_eq_true] at h
  refine sum4_congr fun i k k' j => ?_
  have hb := forallIdx_sound h.2 i k k' j i' j'
  rw [beq_iff_eq] at hb
  rw [hb]

/-- **Soundness mod `q`.** If the Brent equations hold modulo `q`, every entry of
`runScheme s A B` is congruent to the naive product modulo `q` (all integer `A`, `B`).
For `q = 2` this says the scheme is valid over `F₂`. -/
theorem checkBrentMod_sound (q : Int) (s : Scheme) (h : checkBrentMod q s = true)
    (A : Matrix s.n s.m) (B : Matrix s.m s.p) (i : Fin s.n) (j : Fin s.p) :
    q ∣ runScheme s A B i j - matMul A B i j := by
  rw [runScheme_expand, matMul_expand]
  simp only [checkBrentMod, Bool.and_eq_true] at h
  unfold sum4
  rw [← finSum_sub]
  apply finSum_dvd; intro a
  rw [← finSum_sub]
  apply finSum_dvd; intro b
  rw [← finSum_sub]
  apply finSum_dvd; intro c
  rw [← finSum_sub]
  apply finSum_dvd; intro d
  have hb := forallIdx_sound h.2 a b c d i j
  rw [beq_iff_eq] at hb
  rw [← Int.mul_sub]
  exact Int.dvd_trans (Int.dvd_of_emod_eq_zero hb) (Int.dvd_mul_left _ _)

/-! ## Strassen (1969): ⟨2,2,2⟩ in 7 multiplications

    M1 = (A11 + A22)(B11 + B22)     C11 = M1 + M4 - M5 + M7
    M2 = (A21 + A22) B11            C12 = M3 + M5
    M3 = A11 (B12 - B22)            C21 = M2 + M4
    M4 = A22 (B21 - B11)            C22 = M1 - M2 + M3 + M6
    M5 = (A11 + A12) B22
    M6 = (A21 - A11)(B11 + B12)
    M7 = (A12 - A22)(B21 + B22)

Indices are 0-based in the lists: `A11` is `A[0][0]`, `A12` is `A[0][1]`, etc. -/

def strassen : Scheme where
  n := 2
  m := 2
  p := 2
  terms := [
    -- M1 = (A11 + A22)(B11 + B22)
    { U := [[1, 0], [0, 1]],  V := [[1, 0], [0, 1]],  W := [[1, 0], [0, 1]] },
    -- M2 = (A21 + A22) B11
    { U := [[0, 0], [1, 1]],  V := [[1, 0], [0, 0]],  W := [[0, 0], [1, -1]] },
    -- M3 = A11 (B12 - B22)
    { U := [[1, 0], [0, 0]],  V := [[0, 1], [0, -1]], W := [[0, 1], [0, 1]] },
    -- M4 = A22 (B21 - B11)
    { U := [[0, 0], [0, 1]],  V := [[-1, 0], [1, 0]], W := [[1, 0], [1, 0]] },
    -- M5 = (A11 + A12) B22
    { U := [[1, 1], [0, 0]],  V := [[0, 0], [0, 1]],  W := [[-1, 1], [0, 0]] },
    -- M6 = (A21 - A11)(B11 + B12)
    { U := [[-1, 0], [1, 0]], V := [[1, 1], [0, 0]],  W := [[0, 0], [0, 1]] },
    -- M7 = (A12 - A22)(B21 + B22)
    { U := [[0, 1], [0, -1]], V := [[0, 0], [1, 1]],  W := [[1, 0], [0, 0]] }
  ]

theorem strassen_rank : strassen.terms.length = 7 := rfl

/-- The checker accepts Strassen's scheme (kernel evaluation, `decide`). -/
theorem strassen_checkBrent : checkBrent strassen = true := by decide

/-- **Strassen's algorithm is correct** for all 2×2 integer matrices. -/
theorem strassen_correct : ∀ A B : Matrix 2 2, runScheme strassen A B = matMul A B :=
  checkBrent_sound strassen strassen_checkBrent

/-- Strassen with one sign flipped: `W_1[0][0] = -1` (i.e. `C11 = -M1 + M4 - M5 + M7`). -/
def strassenBad : Scheme :=
  { strassen with
    terms := { U := [[1, 0], [0, 1]], V := [[1, 0], [0, 1]], W := [[-1, 0], [0, 1]] } ::
      strassen.terms.tail }

/-- **Negative check:** the checker rejects the corrupted scheme. -/
theorem strassenBad_rejected : checkBrent strassenBad = false := by decide

/-- ... and the corrupted scheme really is wrong: on `A = B = I` it gives `C11 = -1`. -/
theorem strassenBad_wrong :
    runScheme strassenBad (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0)
      ≠ matMul (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0) := by
  intro h
  have := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
  revert this
  decide

/-! ## Modulo 2

A sign flip is invisible mod 2, so the corrupted scheme is still a valid `F₂`
scheme: `checkBrentMod 2` accepts it, and by `checkBrentMod_sound` it computes
`A · B` entrywise mod 2. This shows the mod-2 checker is strictly weaker than
the exact one, as it must be. -/

theorem strassen_checkBrentMod2 : checkBrentMod 2 strassen = true := by decide

theorem strassenBad_checkBrentMod2 : checkBrentMod 2 strassenBad = true := by decide

theorem strassenBad_correct_mod2 (A B : Matrix 2 2) (i j : Fin 2) :
    2 ∣ runScheme strassenBad A B i j - matMul A B i j :=
  checkBrentMod_sound 2 strassenBad strassenBad_checkBrentMod2 A B i j

end SchneewolfMath.MatMul
