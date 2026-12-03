import SchneewolfMath.BusyBeaver.Simulation

namespace SchneewolfMath.BusyBeaver

/-- Most recent write first; absent cells are blank. -/
def readCells : List (Int × Bool) → Int → Bool
  | [], _ => false
  | (p, b) :: cells, x => if x = p then b else readCells cells x

structure FiniteConfig (n : Nat) where
  state : Option (Fin n)
  head : Int
  cells : List (Int × Bool)

noncomputable def FiniteConfig.decode {n : Nat} (c : FiniteConfig n) : Config n :=
  ⟨c.state, c.head, readCells c.cells⟩

def finiteInitial {n : Nat} [NeZero n] : FiniteConfig n :=
  ⟨some ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, 0, []⟩

def finiteStep {n : Nat} (M : Machine n) (c : FiniteConfig n) : Option (FiniteConfig n) :=
  match c.state with
  | none => none
  | some q =>
    let (w, d, q') := M q (readCells c.cells c.head)
    some ⟨q', move d c.head, (c.head, w) :: c.cells⟩

theorem finiteStep_decode {n : Nat} (M : Machine n) (c : FiniteConfig n) :
    step M c.decode = (finiteStep M c).map FiniteConfig.decode := by
  cases c with
  | mk q h t => cases q <;> rfl

def finiteHaltsAt {n : Nat} (M : Machine n) : Nat → FiniteConfig n → Bool
  | 0, c => c.state.isNone
  | k + 1, c => match finiteStep M c with
    | none => false
    | some c' => finiteHaltsAt M k c'

theorem finiteHaltsAt_correct {n : Nat} (M : Machine n) (k : Nat) (c : FiniteConfig n) :
    finiteHaltsAt M k c = haltsAt M k c.decode := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [finiteHaltsAt, haltsAt, finiteStep_decode]
    cases finiteStep M c with
    | none => rfl
    | some c' => exact ih c'

theorem finiteHaltsAt_sound {n : Nat} [NeZero n] (M : Machine n) (k : Nat)
    (h : finiteHaltsAt M k finiteInitial = true) : HaltsIn M k := by
  apply haltsAt_sound
  change haltsAt M k (finiteInitial.decode) = true
  rw [← finiteHaltsAt_correct M k finiteInitial]
  exact h

/-- Equality checker for explicit trace certificates. -/
noncomputable def sameFinite {n : Nat} (c d : FiniteConfig n) : Bool :=
  decide (c.state = d.state) && decide (c.head = d.head) && decide (c.cells = d.cells)

theorem sameFinite_sound {n : Nat} (c d : FiniteConfig n)
    (h : sameFinite c d = true) : c = d := by
  cases c; cases d
  simp only [sameFinite, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

noncomputable def checkNext {n : Nat} (M : Machine n) (c d : FiniteConfig n) : Bool :=
  match finiteStep M c with
  | none => false
  | some c' => sameFinite c' d

theorem checkNext_sound {n : Nat} (M : Machine n) (c d : FiniteConfig n)
    (h : checkNext M c d = true) : step M c.decode = some d.decode := by
  rw [finiteStep_decode]
  unfold checkNext at h
  cases hs : finiteStep M c with
  | none => simp [hs] at h
  | some c' =>
    rw [hs] at h
    rw [sameFinite_sound _ _ h]
    rfl

/-- Check a supplied trace one local step at a time, avoiding expansion of a
large nested simulator expression during kernel reduction. -/
noncomputable def checkTrace {n : Nat} (M : Machine n) : FiniteConfig n → List (FiniteConfig n) → Bool
  | c, [] => c.state.isNone
  | c, d :: ds => checkNext M c d && checkTrace M d ds

theorem checkTrace_sound {n : Nat} (M : Machine n) (ds : List (FiniteConfig n))
    (c : FiniteConfig n) (h : checkTrace M c ds = true) :
    HaltsFrom M ds.length c.decode := by
  induction ds generalizing c with
  | nil =>
    simp only [checkTrace, Option.isNone_iff_eq_none] at h
    exact h
  | cons d ds ih =>
    simp only [checkTrace, Bool.and_eq_true] at h
    simp only [List.length_cons, HaltsFrom, checkNext_sound M c d h.1]
    exact ih d h.2

end SchneewolfMath.BusyBeaver
