import SchneewolfMath.BusyBeaver.Nonhalting

/-!
# The two hardest 4-state holdouts never halt

Coq-BB5 needed its REPWL decider for exactly two 4-state machines:

```text
M1 = 1RB0RB_1LC1RB_---0LD_1RA1LD
M2 = 1RB1LA_1LA0RC_1LD1RC_---0LA
```

Both are bouncers with an explicit three-parameter invariant. Write
`1^k [X] 1^m 0 1^j` for the tape that is blank outside the displayed cells,
whose head cell (holding `0`) is the one in brackets and whose state is `X`.

* M1: family `1^k [D] 1^m 0 1^j` with `m` even and `k + j` odd.
  For `m ≥ 2` it reaches `(k+1, m-2, j+1)` after `2m+1` steps; for `m = 0`
  it reaches `(0, k+j+1, 1)` after `k+2j+5` steps. The start reaches
  `(0, 0, 1)` in 3 steps. (Odd `m` would reach `C` reading `0`, the halting
  entry, which is why parity matters.)
* M2: family `1^k [A] 1^m 0 1^k` with `m` even.
  For `m ≥ 2` it reaches `(k+1, m-2)` after `2m+1` steps; for `m = 0` it
  reaches `(0, 2k+2)` after `k+3` steps. The start is `(0, 0)`.

Each family member reaches another one after a positive number of steps,
and the semantics of `run` guarantees that no halting transition is taken
on the way. Hence no `HaltsIn` time exists. See
`problems/busy-beaver/scripts/hard_machines.py` for the numerical check.
-/

namespace SchneewolfMath.BusyBeaver
namespace BB4Hard

/-! ## Generic machinery -/

/-- The tape after writing `w` at `h`, exactly as `step` builds it. -/
def upd (t : Int → Bool) (h : Int) (w : Bool) : Int → Bool :=
  fun p => if p = h then w else t p

theorem run_one {n : Nat} (M : Machine n) (q : Fin n) (h : Int) (t : Int → Bool)
    {s w : Bool} {d : Dir} {q' : Option (Fin n)}
    (hs : t h = s) (hM : M q s = (w, d, q')) :
    run M 1 ⟨some q, h, t⟩ = some ⟨q', move d h, upd t h w⟩ := by
  simp only [run, step, hs, hM]
  rfl

theorem run_trans {n : Nat} (M : Machine n) {a b : Nat} {c d e : Config n}
    (h1 : run M a c = some d) (h2 : run M b d = some e) : run M (a + b) c = some e := by
  induction a generalizing c with
  | zero =>
    simp only [run] at h1
    cases h1
    simpa only [Nat.zero_add] using h2
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run] at h1 ⊢
    cases hs : step M c with
    | none => simp [hs] at h1
    | some c' =>
      rw [hs] at h1
      exact ih h1

theorem run_eq_of {n : Nat} (M : Machine n) {a : Nat} {c d e : Config n}
    (h : run M a c = some d) (hde : d = e) : run M a c = some e := hde ▸ h

/-- A state that moves right over ones without changing them crosses a block. -/
theorem run_right {n : Nat} (M : Machine n) (q : Fin n)
    (hq : M q true = (true, .R, some q)) :
    ∀ (k : Nat) (h : Int) (t : Int → Bool), (∀ i : Nat, i < k → t (h + i) = true) →
      run M k ⟨some q, h, t⟩ = some ⟨some q, h + k, t⟩ := by
  intro k
  induction k with
  | zero => intro h t _; simp [run]
  | succ k ih =>
    intro h t ht
    have h0 : t h = true := by simpa using ht 0 (by omega)
    have e1 := run_one M q h t h0 hq
    have hu : upd t h true = t := by
      funext p; simp only [upd]; split <;> simp_all
    rw [hu] at e1
    have e2 := ih (move .R h) t (fun i hi => by
      have := ht (i + 1) (by omega)
      simp only [move]
      rwa [show h + ((i + 1 : Nat) : Int) = h + 1 + (i : Int) by omega] at this)
    have := run_trans M e1 e2
    rw [Nat.add_comm] at this
    refine run_eq_of M this ?_
    simp only [move]
    rw [show h + 1 + (k : Int) = h + ((k + 1 : Nat) : Int) by omega]

/-- A state that moves left over ones without changing them crosses a block. -/
theorem run_left {n : Nat} (M : Machine n) (q : Fin n)
    (hq : M q true = (true, .L, some q)) :
    ∀ (k : Nat) (h : Int) (t : Int → Bool), (∀ i : Nat, i < k → t (h - i) = true) →
      run M k ⟨some q, h, t⟩ = some ⟨some q, h - k, t⟩ := by
  intro k
  induction k with
  | zero => intro h t _; simp [run]
  | succ k ih =>
    intro h t ht
    have h0 : t h = true := by simpa using ht 0 (by omega)
    have e1 := run_one M q h t h0 hq
    have hu : upd t h true = t := by
      funext p; simp only [upd]; split <;> simp_all
    rw [hu] at e1
    have e2 := ih (move .L h) t (fun i hi => by
      have := ht (i + 1) (by omega)
      simp only [move]
      rwa [show h - ((i + 1 : Nat) : Int) = h - 1 - (i : Int) by omega] at this)
    have := run_trans M e1 e2
    rw [Nat.add_comm] at this
    refine run_eq_of M this ?_
    simp only [move]
    rw [show h - 1 - (k : Int) = h - ((k + 1 : Nat) : Int) by omega]

/-- Running `m` steps to `d` from a configuration that halts after exactly `k`
steps forces `m ≤ k`, and `d` halts after exactly `k - m` steps. -/
theorem run_haltsFrom {n : Nat} (M : Machine n) :
    ∀ (m k : Nat) (c d : Config n), run M m c = some d → HaltsFrom M k c →
      m ≤ k ∧ HaltsFrom M (k - m) d := by
  intro m
  induction m with
  | zero =>
    intro k c d h hk
    simp only [run] at h; cases h; simpa using hk
  | succ m ihm =>
    intro k c d h hk
    cases k with
    | zero =>
      exfalso
      have hn : c.state = none := hk
      simp only [run, step, hn] at h
      cases c; simp_all
    | succ k =>
      simp only [run] at h
      simp only [HaltsFrom] at hk
      cases hs : step M c with
      | none => simp [hs] at h
      | some c' =>
        rw [hs] at h hk
        have := ihm k c' d h hk
        exact ⟨by omega, by simpa [Nat.succ_sub_succ] using this.2⟩

/-- If every configuration satisfying `P` reaches another one after a positive
number of steps, no configuration satisfying `P` ever halts. -/
theorem progress_neverHalts {n : Nat} (M : Machine n) (P : Config n → Prop)
    (prog : ∀ c, P c → ∃ m d, 0 < m ∧ run M m c = some d ∧ P d) :
    ∀ k c, P c → ¬ HaltsFrom M k c := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro c hc hk
    obtain ⟨m, d, hm, hr, hd⟩ := prog c hc
    obtain ⟨hle, hk'⟩ := run_haltsFrom M m k c d hr hk
    exact ih (k - m) (by omega) d hd hk'

/-! ## Tape families -/


/-- `1^k [0] 1^m 0 1^j` with the bracketed cell at `p`, blank elsewhere. -/
def fam (k m j : Nat) (p x : Int) : Bool :=
  decide ((p - k ≤ x ∧ x < p) ∨ (p < x ∧ x ≤ p + m) ∨ (p + m + 2 ≤ x ∧ x ≤ p + m + 1 + j))

/-- Reading the family tape, possibly through some later writes. -/
theorem upd_apply (t : Int → Bool) (h w x) : upd t h w x = if x = h then w else t x := rfl

theorem fam_true {k m j : Nat} {p x : Int}
    (hx : (p - k ≤ x ∧ x < p) ∨ (p < x ∧ x ≤ p + m) ∨ (p + m + 2 ≤ x ∧ x ≤ p + m + 1 + j)) :
    fam k m j p x = true := by
  simp only [fam, decide_eq_true_eq]; exact hx

theorem fam_false {k m j : Nat} {p x : Int}
    (hx : ¬ ((p - k ≤ x ∧ x < p) ∨ (p < x ∧ x ≤ p + m) ∨
      (p + m + 2 ≤ x ∧ x ≤ p + m + 1 + j))) :
    fam k m j p x = false := by
  simp only [fam, decide_eq_false_iff_not]; exact hx

theorem run_one' {n : Nat} (M : Machine n) (q : Fin n) (h : Int) (t : Int → Bool)
    {s w : Bool} {d : Dir} {q' : Option (Fin n)} {h' : Int}
    (hs : t h = s) (hM : M q s = (w, d, q')) (hh : move d h = h') :
    run M 1 ⟨some q, h, t⟩ = some ⟨q', h', upd t h w⟩ := hh ▸ run_one M q h t hs hM

/-- Discharge a tape read through a chain of `upd` writes over a family tape. -/
syntax "tape_tac" ident : tactic
/-- Prove a pointwise tape identity between an `upd` chain and a family tape. -/
syntax "fam_tac" ident : tactic
macro_rules
  | `(tactic| tape_tac $h) =>
    `(tactic| ((simp only [upd_apply, move, $h:ident]; repeat' split) <;>
        first
        | (exfalso; omega)
        | rfl
        | exact fam_true (by omega)
        | exact fam_false (by omega)))
  | `(tactic| fam_tac $h) =>
    `(tactic| ((simp only [upd_apply, $h:ident]; repeat' split) <;>
        first
        | (exfalso; omega)
        | (simp only [fam]; congr 1; apply propext; omega)
        | (rw [fam_true (by omega)])
        | (rw [fam_false (by omega)])))

/-- Tape of a sweep step (`m = i + 2`), shared by both machines. -/
def sweepTape (t : Int → Bool) (p : Int) (i : Nat) : Int → Bool :=
  upd (upd (upd (upd t p true) (p + 1) false) (p + i + 3) true) (p + i + 2) false

theorem sweepTape_fam (t : Int → Bool) (k i j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k (i + 2) j p x) :
    ∀ x, sweepTape t p i x = fam (k + 1) i (j + 1) (p + 1) x := by
  intro x
  simp only [sweepTape, upd_apply, ht]
  by_cases h1 : x = p + i + 2
  · rw [if_pos h1, fam_false (by omega)]
  rw [if_neg h1]
  by_cases h2 : x = p + i + 3
  · rw [if_pos h2, fam_true (by omega)]
  rw [if_neg h2]
  by_cases h3 : x = p + 1
  · rw [if_pos h3, fam_false (by omega)]
  rw [if_neg h3]
  by_cases h4 : x = p
  · rw [if_pos h4, fam_true (by omega)]
  rw [if_neg h4]
  simp only [fam]
  congr 1
  apply propext
  omega

/-! ## M1 = `1RB0RB_1LC1RB_---0LD_1RA1LD`

| state | read 0 | read 1 |
|-------|--------|--------|
| A = 0 | 1RB    | 0RB    |
| B = 1 | 1LC    | 1RB    |
| C = 2 | `---`  | 0LD    |
| D = 3 | 1RA    | 1LD    |

The undefined entry `C0` is encoded as `1RZ`: `(true, .R, none)`. Its write
and move are irrelevant to `HaltsIn`, which only counts the step that enters
`none`; in any case the proof below shows the entry is never used.
-/
def M1 : Machine 4
  | 0, false => (true, .R, some 1)
  | 0, true => (false, .R, some 1)
  | 1, false => (true, .L, some 2)
  | 1, true => (true, .R, some 1)
  | 2, false => (true, .R, none)
  | 2, true => (false, .L, some 3)
  | 3, false => (true, .R, some 0)
  | 3, true => (true, .L, some 3)

/-- M1 sweep: `1^k [D] 1^(i+2) 0 1^j` to `1^(k+1) [D] 1^i 0 1^(j+1)`. -/
theorem m1_sweep (t : Int → Bool) (k i j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k (i + 2) j p x) :
    run M1 (2 * i + 5) ⟨some 3, p, t⟩ = some ⟨some 3, p + 1, sweepTape t p i⟩ := by
  have e1 := run_one' M1 3 p t (h' := p + 1) (s := false) (by tape_tac ht) rfl rfl
  have e2 := run_one' M1 0 (p + 1) (upd t p true) (h' := p + 2) (s := true)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e3 := run_right M1 1 rfl (i + 1) (p + 2) (upd (upd t p true) (p + 1) false)
    (fun x hx => by tape_tac ht)
  have e4 := run_one' M1 1 (p + 2 + ((i + 1 : Nat) : Int))
    (upd (upd t p true) (p + 1) false) (h' := p + i + 2) (s := false)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e5 := run_one' M1 2 (p + i + 2)
    (upd (upd (upd t p true) (p + 1) false) (p + 2 + ((i + 1 : Nat) : Int)) true)
    (h' := p + i + 1) (s := true) (by tape_tac ht) rfl (by simp only [move]; omega)
  have e6 := run_left M1 3 rfl i (p + i + 1)
    (upd (upd (upd (upd t p true) (p + 1) false) (p + 2 + ((i + 1 : Nat) : Int)) true)
      (p + i + 2) false)
    (fun x hx => by tape_tac ht)
  have := run_trans M1 e1 (run_trans M1 e2 (run_trans M1 e3
    (run_trans M1 e4 (run_trans M1 e5 e6))))
  rw [show 1 + (1 + (i + 1 + (1 + (1 + i)))) = 2 * i + 5 by omega] at this
  refine run_eq_of M1 this ?_
  rw [show p + i + 1 - (i : Int) = p + 1 by omega,
    show p + 2 + ((i + 1 : Nat) : Int) = p + i + 3 by omega]
  rfl

/-- Tape after M1's turnaround from `1^k [D] 0 1^j`. -/
def m1ResetTape (t : Int → Bool) (p : Int) (j : Nat) : Int → Bool :=
  upd (upd (upd (upd t p true) (p + 1) true) (p + j + 2) true) (p + j + 1) false

/-- M1 turnaround: `1^k [D] 0 1^j` to `[D] 1^(k+j+1) 0 1`. -/
theorem m1_reset (t : Int → Bool) (k j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k 0 j p x) :
    run M1 (k + 2 * j + 5) ⟨some 3, p, t⟩ = some ⟨some 3, p - k - 1, m1ResetTape t p j⟩ := by
  have e1 := run_one' M1 3 p t (h' := p + 1) (s := false) (by tape_tac ht) rfl rfl
  have e2 := run_one' M1 0 (p + 1) (upd t p true) (h' := p + 2) (s := false)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e3 := run_right M1 1 rfl j (p + 2) (upd (upd t p true) (p + 1) true)
    (fun x hx => by tape_tac ht)
  have e4 := run_one' M1 1 (p + 2 + (j : Int))
    (upd (upd t p true) (p + 1) true) (h' := p + j + 1) (s := false)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e5 := run_one' M1 2 (p + j + 1)
    (upd (upd (upd t p true) (p + 1) true) (p + 2 + (j : Int)) true)
    (h' := p + j) (s := true) (by tape_tac ht) rfl (by simp only [move]; omega)
  have e6 := run_left M1 3 rfl (k + j + 1) (p + j)
    (upd (upd (upd (upd t p true) (p + 1) true) (p + 2 + (j : Int)) true)
      (p + j + 1) false)
    (fun x hx => by tape_tac ht)
  have := run_trans M1 e1 (run_trans M1 e2 (run_trans M1 e3
    (run_trans M1 e4 (run_trans M1 e5 e6))))
  rw [show 1 + (1 + (j + (1 + (1 + (k + j + 1))))) = k + 2 * j + 5 by omega] at this
  refine run_eq_of M1 this ?_
  rw [show p + j - ((k + j + 1 : Nat) : Int) = p - k - 1 by omega,
    show p + 2 + (j : Int) = p + j + 2 by omega]
  rfl

theorem m1ResetTape_fam (t : Int → Bool) (k j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k 0 j p x) :
    ∀ x, m1ResetTape t p j x = fam 0 (k + j + 1) 1 (p - k - 1) x := by
  intro x
  simp only [m1ResetTape]
  fam_tac ht

/-- The M1 invariant: `1^k [D] 1^(2i) 0 1^j` with `k + j` odd. -/
def Inv1 (c : Config 4) : Prop :=
  c.state = some 3 ∧ ∃ k i j : Nat, (k + j) % 2 = 1 ∧ ∀ x, c.tape x = fam k (2 * i) j c.head x

theorem inv1_progress (c : Config 4) (hc : Inv1 c) :
    ∃ m d, 0 < m ∧ run M1 m c = some d ∧ Inv1 d := by
  obtain ⟨q, p, t⟩ := c
  obtain ⟨hq, k, i, j, hkj, ht⟩ := hc
  simp only at hq ht
  subst hq
  cases i with
  | zero =>
    have ht' : ∀ x, t x = fam k 0 j p x := fun x => ht x
    refine ⟨_, _, by omega, m1_reset t k j p ht', rfl, 0, (k + j + 1) / 2, 1, by omega, ?_⟩
    intro x
    show m1ResetTape t p j x = fam 0 (2 * ((k + j + 1) / 2)) 1 (p - k - 1) x
    rw [m1ResetTape_fam t k j p ht' x, show 2 * ((k + j + 1) / 2) = k + j + 1 by omega]
  | succ i =>
    have ht' : ∀ x, t x = fam k (2 * i + 2) j p x := fun x => by
      rw [ht x, show 2 * (i + 1) = 2 * i + 2 by omega]
    refine ⟨_, _, by omega, m1_sweep t k (2 * i) j p ht', rfl, k + 1, i, j + 1, by omega, ?_⟩
    exact sweepTape_fam t k (2 * i) j p ht'

/-- The start reaches `[D] 0 1` (i.e. `k = 0, m = 0, j = 1`) after three steps. -/
theorem m1_start : run M1 3 initial =
    some ⟨some 3, -1, upd (upd (upd blankTape 0 true) 1 true) 0 false⟩ := by
  rfl

theorem m1_nonhalting : ∀ k, ¬ HaltsIn M1 k := by
  intro k hk
  obtain ⟨_, hk'⟩ := run_haltsFrom M1 3 k initial _ m1_start hk
  refine progress_neverHalts M1 Inv1 inv1_progress (k - 3) _ ⟨rfl, 0, 0, 1, rfl, ?_⟩ hk'
  intro x
  show upd (upd (upd blankTape 0 true) 1 true) 0 false x = fam 0 0 1 (-1) x
  simp only [upd_apply, blankTape]
  repeat' split
  all_goals first
    | (exfalso; omega)
    | (rw [fam_true (by omega)])
    | (rw [fam_false (by omega)])

/-! ## M2 = `1RB1LA_1LA0RC_1LD1RC_---0LA`

| state | read 0 | read 1 |
|-------|--------|--------|
| A = 0 | 1RB    | 1LA    |
| B = 1 | 1LA    | 0RC    |
| C = 2 | 1LD    | 1RC    |
| D = 3 | `---`  | 0LA    |

The undefined entry `D0` is encoded as `1RZ`: `(true, .R, none)`. Its write
and move are irrelevant to `HaltsIn`; the proof shows it is never used.
-/
def M2 : Machine 4
  | 0, false => (true, .R, some 1)
  | 0, true => (true, .L, some 0)
  | 1, false => (true, .L, some 0)
  | 1, true => (false, .R, some 2)
  | 2, false => (true, .L, some 3)
  | 2, true => (true, .R, some 2)
  | 3, false => (true, .R, none)
  | 3, true => (false, .L, some 0)

/-- M2 sweep: `1^k [A] 1^(i+2) 0 1^j` to `1^(k+1) [A] 1^i 0 1^(j+1)`. -/
theorem m2_sweep (t : Int → Bool) (k i j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k (i + 2) j p x) :
    run M2 (2 * i + 5) ⟨some 0, p, t⟩ = some ⟨some 0, p + 1, sweepTape t p i⟩ := by
  have e1 := run_one' M2 0 p t (h' := p + 1) (s := false) (by tape_tac ht) rfl rfl
  have e2 := run_one' M2 1 (p + 1) (upd t p true) (h' := p + 2) (s := true)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e3 := run_right M2 2 rfl (i + 1) (p + 2) (upd (upd t p true) (p + 1) false)
    (fun x hx => by tape_tac ht)
  have e4 := run_one' M2 2 (p + 2 + ((i + 1 : Nat) : Int))
    (upd (upd t p true) (p + 1) false) (h' := p + i + 2) (s := false)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e5 := run_one' M2 3 (p + i + 2)
    (upd (upd (upd t p true) (p + 1) false) (p + 2 + ((i + 1 : Nat) : Int)) true)
    (h' := p + i + 1) (s := true) (by tape_tac ht) rfl (by simp only [move]; omega)
  have e6 := run_left M2 0 rfl i (p + i + 1)
    (upd (upd (upd (upd t p true) (p + 1) false) (p + 2 + ((i + 1 : Nat) : Int)) true)
      (p + i + 2) false)
    (fun x hx => by tape_tac ht)
  have := run_trans M2 e1 (run_trans M2 e2 (run_trans M2 e3
    (run_trans M2 e4 (run_trans M2 e5 e6))))
  rw [show 1 + (1 + (i + 1 + (1 + (1 + i)))) = 2 * i + 5 by omega] at this
  refine run_eq_of M2 this ?_
  rw [show p + i + 1 - (i : Int) = p + 1 by omega,
    show p + 2 + ((i + 1 : Nat) : Int) = p + i + 3 by omega]
  rfl

/-- M2 turnaround: `1^k [A] 0 1^j` to `[A] 1^(k+j+2)` (then `j = k` in the family). -/
theorem m2_reset (t : Int → Bool) (k j : Nat) (p : Int)
    (ht : ∀ x, t x = fam k 0 j p x) :
    run M2 (k + 3) ⟨some 0, p, t⟩ =
      some ⟨some 0, p - k - 1, upd (upd t p true) (p + 1) true⟩ := by
  have e1 := run_one' M2 0 p t (h' := p + 1) (s := false) (by tape_tac ht) rfl rfl
  have e2 := run_one' M2 1 (p + 1) (upd t p true) (h' := p) (s := false)
    (by tape_tac ht) rfl (by simp only [move]; omega)
  have e3 := run_left M2 0 rfl (k + 1) p (upd (upd t p true) (p + 1) true)
    (fun x hx => by tape_tac ht)
  have := run_trans M2 e1 (run_trans M2 e2 e3)
  rw [show 1 + (1 + (k + 1)) = k + 3 by omega] at this
  refine run_eq_of M2 this ?_
  rw [show p - ((k + 1 : Nat) : Int) = p - k - 1 by omega]

theorem m2ResetTape_fam (t : Int → Bool) (k : Nat) (p : Int)
    (ht : ∀ x, t x = fam k 0 k p x) :
    ∀ x, upd (upd t p true) (p + 1) true x = fam 0 (2 * k + 2) 0 (p - k - 1) x := by
  intro x
  fam_tac ht

/-- The M2 invariant: `1^k [A] 1^(2i) 0 1^k`. -/
def Inv2 (c : Config 4) : Prop :=
  c.state = some 0 ∧ ∃ k i : Nat, ∀ x, c.tape x = fam k (2 * i) k c.head x

theorem inv2_progress (c : Config 4) (hc : Inv2 c) :
    ∃ m d, 0 < m ∧ run M2 m c = some d ∧ Inv2 d := by
  obtain ⟨q, p, t⟩ := c
  obtain ⟨hq, k, i, ht⟩ := hc
  simp only at hq ht
  subst hq
  cases i with
  | zero =>
    have ht' : ∀ x, t x = fam k 0 k p x := fun x => ht x
    refine ⟨_, _, by omega, m2_reset t k k p ht', rfl, 0, k + 1, ?_⟩
    intro x
    show upd (upd t p true) (p + 1) true x = fam 0 (2 * (k + 1)) 0 (p - k - 1) x
    rw [m2ResetTape_fam t k p ht' x, show 2 * (k + 1) = 2 * k + 2 by omega]
  | succ i =>
    have ht' : ∀ x, t x = fam k (2 * i + 2) k p x := fun x => by
      rw [ht x, show 2 * (i + 1) = 2 * i + 2 by omega]
    refine ⟨_, _, by omega, m2_sweep t k (2 * i) k p ht', rfl, k + 1, i, ?_⟩
    exact sweepTape_fam t k (2 * i) k p ht'

theorem m2_nonhalting : ∀ k, ¬ HaltsIn M2 k := by
  intro k
  refine progress_neverHalts M2 Inv2 inv2_progress k _ ⟨rfl, 0, 0, ?_⟩
  intro x
  exact (fam_false (by omega)).symm

end BB4Hard
end SchneewolfMath.BusyBeaver
