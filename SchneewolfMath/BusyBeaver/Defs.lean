namespace SchneewolfMath.BusyBeaver

/-!
Trusted two-symbol, two-way-infinite-tape semantics.
A transition always writes and moves, then enters its optional target state.
`none` is the halted state, not a missing uncounted instruction. Thus entering
`none` costs one step, including its write and move. No step follows a halt.
The initial state is 0, the head is at 0, and every tape cell is false (0).
-/

inductive Dir where
  | L | R

abbrev Action (n : Nat) := Bool × Dir × Option (Fin n)
abbrev Machine (n : Nat) := Fin n → Bool → Action n

structure Config (n : Nat) where
  state : Option (Fin n)
  head : Int
  tape : Int → Bool

def move : Dir → Int → Int
  | .L, p => p - 1
  | .R, p => p + 1

def blankTape (_ : Int) : Bool := false

def initial {n : Nat} [NeZero n] : Config n :=
  ⟨some ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, 0, blankTape⟩

/-- A halted configuration has no successor. An active configuration executes
one instruction, including the write and move of a halting instruction. -/
def step {n : Nat} (M : Machine n) (c : Config n) : Option (Config n) :=
  match c.state with
  | none => none
  | some q =>
    let (w, d, q') := M q (c.tape c.head)
    some ⟨q', move d c.head, fun p => if p = c.head then w else c.tape p⟩

/-- Exactly `k` transitions until the halted state; stepping past it is false. -/
def HaltsFrom {n : Nat} (M : Machine n) : Nat → Config n → Prop
  | 0, c => c.state = none
  | k + 1, c => match step M c with
    | none => False
    | some c' => HaltsFrom M k c'

def HaltsIn {n : Nat} [NeZero n] (M : Machine n) (k : Nat) : Prop :=
  HaltsFrom M k initial

/-- The runtime Busy Beaver value is exactly `bound`. -/
def BB (n bound : Nat) [NeZero n] : Prop :=
  (∃ M : Machine n, HaltsIn M bound) ∧
    ∀ (M : Machine n) (k : Nat), HaltsIn M k → k ≤ bound

end SchneewolfMath.BusyBeaver
