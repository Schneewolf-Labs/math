import SchneewolfMath.BusyBeaver.Defs

namespace SchneewolfMath.BusyBeaver

/-!
# Window abstraction of configurations

An abstract configuration `ACfg n` keeps the state, the symbol under the head,
and two finite lists: the cells to the left of the head (nearest first) and to
the right (nearest first). Beyond each list, a flag `lz`/`rz` says either
"all blank" (`true`) or "unknown" (`false`).

* With large enough lists and both flags `true`, this is an exact zipper
  simulator (used for halting proofs, `simHalt`).
* With lists truncated to length `d`, it is a sound over-approximation
  (used for non-halting proofs: cyclers and translated cyclers, `closedB`).

The single semantic fact (`succs_sound`) is that every concrete step is
matched by some abstract successor.
-/

/-- `nth l i`: the `i`-th entry of `l`, `false` past the end. -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

theorem nth_ge : ∀ (l : List Bool) (i : Nat), l.length ≤ i → nth l i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, i + 1, h => nth_ge l i (by simp at h; omega)

/-- `anyTrue l`: some entry is `true`. -/
def anyTrue : List Bool → Bool
  | [] => false
  | x :: l => x || anyTrue l

theorem nth_of_anyTrue : ∀ (l : List Bool) (i : Nat), anyTrue l = false → nth l i = false
  | [], _, _ => rfl
  | x :: l, 0, h => by simp [anyTrue] at h; simp [nth, h.1]
  | x :: l, i + 1, h => by simp [anyTrue] at h; exact nth_of_anyTrue l i h.2

/-- Keep the first `d` cells; the flag says whether all dropped cells are blank. -/
def trunc : Nat → List Bool → List Bool × Bool
  | _, [] => ([], true)
  | 0, x :: l => ([], !anyTrue (x :: l))
  | d + 1, x :: l => ((x :: (trunc d l).1), (trunc d l).2)

theorem trunc_spec : ∀ (d : Nat) (l : List Bool),
    (trunc d l).1.length ≤ l.length ∧
    (∀ i, i < (trunc d l).1.length → nth (trunc d l).1 i = nth l i) ∧
    ((trunc d l).2 = true → ∀ i, (trunc d l).1.length ≤ i → nth l i = false)
  | _, [] => by
    refine ⟨by simp [trunc], fun i h => by simp [trunc] at h, fun _ i _ => rfl⟩
  | 0, x :: l => by
    refine ⟨by simp [trunc], fun i h => by simp [trunc] at h, fun h i _ => ?_⟩
    simp only [trunc, Bool.not_eq_true'] at h
    exact nth_of_anyTrue _ i h
  | d + 1, x :: l => by
    obtain ⟨h1, h2, h3⟩ := trunc_spec d l
    refine ⟨by simp [trunc]; omega, fun i h => ?_, fun h i hi => ?_⟩
    · cases i with
      | zero => rfl
      | succ i => simp [trunc] at h; exact h2 i (by omega)
    · cases i with
      | zero => simp [trunc] at hi
      | succ i => simp [trunc] at hi h; exact h3 h i (by omega)

/-- `Side g l f`: list `l` with flag `f` describes the half-tape `g`
(`g i` = the cell at distance `i + 1` from the head). Cells inside the list are
exact; cells past the list are blank if `f = true` and unconstrained otherwise. -/
def Side (g : Nat → Bool) (l : List Bool) (f : Bool) : Prop :=
  ∀ i, (i < l.length ∨ f = true) → g i = nth l i

theorem Side.congr {g g' : Nat → Bool} {l f} (h : Side g l f) (e : ∀ i, g' i = g i) :
    Side g' l f := fun i hi => (e i).trans (h i hi)

theorem Side.cons {g g' : Nat → Bool} {l f} (b : Bool) (h : Side g l f)
    (h0 : g' 0 = b) (hs : ∀ i, g' (i + 1) = g i) : Side g' (b :: l) f := by
  intro i hi
  cases i with
  | zero => exact h0
  | succ i =>
    rw [hs]
    apply h i
    simp only [List.length_cons] at hi
    rcases hi with hi | hi
    · exact Or.inl (by omega)
    · exact Or.inr hi

theorem Side.trunc {g : Nat → Bool} {l f} (d : Nat) (h : Side g l f) :
    Side g (BusyBeaver.trunc d l).1 (f && (BusyBeaver.trunc d l).2) := by
  obtain ⟨h1, h2, h3⟩ := trunc_spec d l
  intro i hi
  by_cases hl : i < (BusyBeaver.trunc d l).1.length
  · rw [h2 i hl]; exact h i (Or.inl (by omega))
  · simp only [Bool.and_eq_true] at hi
    rcases hi with hi | ⟨hf, hz⟩
    · exact absurd hi hl
    · rw [nth_ge _ i (by omega), h i (Or.inr hf)]
      exact h3 hz i (by omega)

/-- Pop the nearest cell of a side. If the list is empty: a blank if the flag
says blank, otherwise both possibilities. Results are built with `k`. -/
def pop {α : Type} (l : List Bool) (f : Bool) (k : Bool → List Bool → Bool → α) : List α :=
  match l with
  | x :: l' => [k x l' f]
  | [] => if f then [k false [] true] else [k false [] false, k true [] false]

theorem Side.pop {α : Type} {g : Nat → Bool} {l f} (k : Bool → List Bool → Bool → α)
    (h : Side g l f) :
    ∃ x l' f', k x l' f' ∈ BusyBeaver.pop l f k ∧ g 0 = x ∧ Side (fun i => g (i + 1)) l' f' := by
  cases l with
  | cons x l' =>
    refine ⟨x, l', f, by simp [BusyBeaver.pop], h 0 (Or.inl (by simp)), fun i hi => ?_⟩
    apply h (i + 1)
    rcases hi with hi | hi
    · exact Or.inl (by simp; omega)
    · exact Or.inr hi
  | nil =>
    cases f with
    | true =>
      refine ⟨false, [], true, by simp [BusyBeaver.pop], h 0 (Or.inr rfl), fun i _ => ?_⟩
      exact h (i + 1) (Or.inr rfl)
    | false =>
      refine ⟨g 0, [], false, ?_, rfl, fun i hi => by simp at hi⟩
      cases g 0 <;> simp [BusyBeaver.pop]

/-- Abstract configuration (see module docstring). -/
structure ACfg (n : Nat) where
  q : Fin n
  L : List Bool
  cur : Bool
  R : List Bool
  lz : Bool
  rz : Bool

/-- Equality test on bit lists (hand-written: no derived instances). -/
def eqL : List Bool → List Bool → Bool
  | [], [] => true
  | x :: l, y :: m => decide (x = y) && eqL l m
  | _, _ => false

theorem eqL_sound : ∀ l m, eqL l m = true → l = m
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    simp only [eqL, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eqL_sound l m h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

/-- Equality test on abstract configurations. -/
def ACfg.eqB {n : Nat} (a b : ACfg n) : Bool :=
  decide (a.q.val = b.q.val) && eqL a.L b.L && decide (a.cur = b.cur) && eqL a.R b.R &&
    decide (a.lz = b.lz) && decide (a.rz = b.rz)

theorem ACfg.eqB_sound {n : Nat} (a b : ACfg n) (h : a.eqB b = true) : a = b := by
  obtain ⟨q, L, cur, R, lz, rz⟩ := a
  obtain ⟨q', L', cur', R', lz', rz'⟩ := b
  simp only [ACfg.eqB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [Fin.ext h1, eqL_sound _ _ h2, h3, eqL_sound _ _ h4, h5, h6]

/-- Membership test. -/
def memA {n : Nat} (a : ACfg n) : List (ACfg n) → Bool
  | [] => false
  | b :: l => a.eqB b || memA a l

theorem memA_sound {n : Nat} (a : ACfg n) : ∀ l, memA a l = true → a ∈ l
  | [], h => by simp [memA] at h
  | b :: l, h => by
    simp only [memA, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [ACfg.eqB_sound a b h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memA_sound a l h)

/-- `a` describes the concrete configuration `c`. -/
def Abs {n : Nat} (a : ACfg n) (c : Config n) : Prop :=
  c.state = a.q ∧ c.tape c.pos = a.cur ∧
  Side (fun i => c.tape (c.pos - 1 - (i : Int))) a.L a.lz ∧
  Side (fun i => c.tape (c.pos + 1 + (i : Int))) a.R a.rz

/-- Abstract successors, keeping at most `d` cells on the side the head
leaves. Empty for a halting transition. -/
def succs {n : Nat} (M : Machine n) (d : Nat) (a : ACfg n) : List (ACfg n) :=
  let t := M a.q a.cur
  match t.next with
  | none => []
  | some q =>
    match t.dir with
    | .R => pop a.R a.rz (fun x R' rz' =>
        ⟨q, (trunc d (t.write :: a.L)).1, x, R', a.lz && (trunc d (t.write :: a.L)).2, rz'⟩)
    | .L => pop a.L a.lz (fun x L' lz' =>
        ⟨q, L', x, (trunc d (t.write :: a.R)).1, lz', a.rz && (trunc d (t.write :: a.R)).2⟩)

theorem step_none_iff {n : Nat} (M : Machine n) {a : ACfg n} {c : Config n} (h : Abs a c) :
    step M c = none ↔ (M a.q a.cur).next = none := by
  obtain ⟨hs, hc, -, -⟩ := h
  unfold step
  rw [hc, hs]
  generalize M a.q a.cur = t
  obtain ⟨w, dir, next⟩ := t
  cases next <;> simp

theorem succs_sound {n : Nat} (M : Machine n) (d : Nat) {a : ACfg n} {c c' : Config n}
    (h : Abs a c) (hstep : step M c = some c') : ∃ a' ∈ succs M d a, Abs a' c' := by
  obtain ⟨hs, hc, hL, hR⟩ := h
  unfold step at hstep
  rw [hc, hs] at hstep
  unfold succs
  generalize M a.q a.cur = t at hstep ⊢
  obtain ⟨w, dir, next⟩ := t
  cases next with
  | none => simp at hstep
  | some q =>
    simp only [Option.some.injEq] at hstep
    subst hstep
    cases dir with
    | R =>
      simp only [Dir.delta]
      obtain ⟨x, R', rz', hmem, hx, hR'⟩ := Side.pop (fun x R' rz' =>
        (⟨q, (trunc d (w :: a.L)).1, x, R', a.lz && (trunc d (w :: a.L)).2, rz'⟩ : ACfg n)) hR
      refine ⟨_, hmem, rfl, ?_, ?_, ?_⟩
      · simp only
        rw [if_neg (by omega)]
        rw [← hx]; simp
      · apply Side.trunc
        apply Side.cons w hL
        · simp
        · intro i
          simp only
          rw [if_neg (by omega)]
          congr 1; omega
      · apply hR'.congr
        intro i
        simp only
        rw [if_neg (by omega)]
        congr 1; omega
    | L =>
      simp only [Dir.delta]
      obtain ⟨x, L', lz', hmem, hx, hL'⟩ := Side.pop (fun x L' lz' =>
        (⟨q, L', x, (trunc d (w :: a.R)).1, lz', a.rz && (trunc d (w :: a.R)).2⟩ : ACfg n)) hL
      refine ⟨_, hmem, rfl, ?_, ?_, ?_⟩
      · simp only
        rw [if_neg (by omega)]
        rw [← hx]; congr 1; omega
      · apply hL'.congr
        intro i
        simp only
        rw [if_neg (by omega)]
        congr 1; omega
      · apply Side.trunc
        apply Side.cons w hR
        · simp only; rw [if_pos (by omega)]
        · intro i
          simp only
          rw [if_neg (by omega)]
          congr 1; omega

/-- The abstract start configuration. -/
def initA (n : Nat) : ACfg (n + 1) := ⟨0, [], false, [], true, true⟩

theorem abs_init (n : Nat) : Abs (initA n) (init n) := by
  refine ⟨rfl, rfl, fun i _ => ?_, fun i _ => ?_⟩ <;> rfl

end SchneewolfMath.BusyBeaver
