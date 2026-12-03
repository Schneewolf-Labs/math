namespace SchneewolfMath.BusyBeaver

/-!
# Busy Beaver: trusted definitions

Everything a reader must check to trust `bb2` is in this file.

## Conventions (match bbchallenge.org)

* Two symbols, `false` (= 0, blank) and `true` (= 1).
* A machine with `n` states maps every (state, read symbol) to a transition
  `Trans n`: a symbol to write, a direction to move, and a target state
  `next : Option (Fin n)`. `next = none` is the halting state `Z`: the machine
  writes, moves and halts. bbchallenge's `1RZ` is `⟨true, .R, none⟩`.
  (bbchallenge's "undefined" transition `---` is not representable; a machine
  with `---` that reaches it behaves, for step counting, exactly like the same
  machine with `1RZ` there.)
* The machine starts in state `0` (bbchallenge's `A`), at position `0`, on the
  all-blank tape.
* One step = one transition. The halting transition counts as a step. So
  `HaltsIn M k` means: steps `1 .. k-1` go to a real state, and step `k` takes a
  halting transition. Under this convention the bbchallenge champions
  `1RB1LB_1LA1RZ`, `1RB1RZ_1LB0RC_1LC1LA`, `1RB1LB_1LA0LC_1RZ1LD_1RD0RA` halt in
  6, 21 and 107 steps.
-/

/-- Head movement direction. -/
inductive Dir where
  | L
  | R

/-- Head displacement of a direction. -/
def Dir.delta : Dir → Int
  | .L => -1
  | .R => 1

/-- A transition: write `write`, move `dir`, go to `next` (`none` = halt). -/
structure Trans (n : Nat) where
  write : Bool
  dir : Dir
  next : Option (Fin n)

/-- A 2-symbol Turing machine with `n` states. -/
abbrev Machine (n : Nat) := Fin n → Bool → Trans n

/-- A configuration: current state, head position, and the whole tape. -/
structure Config (n : Nat) where
  state : Fin n
  pos : Int
  tape : Int → Bool

/-- The all-blank tape. -/
def blankTape (_ : Int) : Bool := false

/-- Start: state `0`, position `0`, all-blank tape. -/
def init (n : Nat) : Config (n + 1) :=
  { state := 0, pos := 0, tape := blankTape }

/-- One step. Read the symbol under the head and take that transition: write,
move, and change state. Returns `none` exactly when the transition taken is a
halting one (the step still counts; the post-halt configuration is irrelevant
and discarded). -/
def step {n : Nat} (M : Machine n) (c : Config n) : Option (Config n) :=
  let t := M c.state (c.tape c.pos)
  match t.next with
  | none => none
  | some q =>
    some { state := q
           pos := c.pos + t.dir.delta
           tape := fun j => if j = c.pos then t.write else c.tape j }

/-- `run M k`: the configuration after `k` non-halting steps from `init`,
or `none` if the machine halted at or before step `k`. -/
def run {n : Nat} (M : Machine (n + 1)) : Nat → Option (Config (n + 1))
  | 0 => some (init n)
  | k + 1 =>
    match run M k with
    | none => none
    | some c => step M c

/-- `M` halts at exactly step `k`: after `j = k - 1` ordinary steps it is in a
configuration `c` whose transition is a halting one. -/
def HaltsIn {n : Nat} (M : Machine (n + 1)) (k : Nat) : Prop :=
  ∃ j c, k = j + 1 ∧ run M j = some c ∧ step M c = none

end SchneewolfMath.BusyBeaver
