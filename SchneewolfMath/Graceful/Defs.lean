import Std

namespace SchneewolfMath.Graceful

/-!
A parent array is stored by successive extension: vertex 0 is the root, and
vertex `n + 1` chooses a parent in `Fin (n + 1)`. Thus every nonroot parent
strictly precedes its child. `empty` handles the harmless zero-vertex case.
This is a plain encoding of arrays with `par 0 = 0` and `par i < i` for `i > 0`.

Any finite nonempty tree can be rooted and its vertices ordered with parents
before children (for example, breadth first). This gives one of these arrays;
transporting vertex labels along the resulting isomorphism preserves every
edge difference. We therefore enumerate all parent arrays, without choosing
canonical representatives or relying on an isomorphism-class count. The formal
statements below use this representation of trees, not an external graph API.
-/

inductive ParentArray : Nat → Type where
  | empty : ParentArray 0
  | root : ParentArray 1
  | snoc {n : Nat} (par : ParentArray (n + 1)) (parent : Fin (n + 1)) :
      ParentArray (n + 2)

/-- The root is its own parent; every other vertex has its stored parent. -/
def ParentArray.parent : {n : Nat} → ParentArray n → Fin n → Fin n
  | _, .empty, i => nomatch i
  | _, .root, _ => 0
  | n + 2, .snoc par p, i =>
      if h : i.val < n + 1 then (par.parent ⟨i.val, h⟩).castSucc else p.castSucc

/-- List-literal certificate key: parents of vertices 1, ..., n-1. -/
def ParentArray.code : {n : Nat} → ParentArray n → List Nat
  | _, .empty => []
  | _, .root => []
  | _, .snoc par p => par.code ++ [p.val]

theorem ParentArray.parent_zero {n : Nat} (par : ParentArray (n + 1)) :
    (par.parent 0).val = 0 := by
  cases par with
  | root => rfl
  | snoc par p =>
    simp only [parent, Fin.val_zero, Nat.zero_lt_succ, dite_true, Fin.castSucc]
    exact par.parent_zero

theorem ParentArray.parent_lt {n : Nat} (par : ParentArray n) (i : Fin n)
    (hi : 0 < i.val) : (par.parent i).val < i.val := by
  induction par with
  | empty => exact Fin.elim0 i
  | root => have := i.isLt; omega
  | @snoc n par p ih =>
    simp only [parent]
    split
    · exact ih _ hi
    · have := i.isLt; have := p.isLt; exact Nat.lt_of_lt_of_le p.isLt (by omega)

/-- All vertices except the root, each indexing exactly one edge. -/
noncomputable def nonRoots (n : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun i => i.val != 0)

/-- Each nonroot contributes the undirected edge joining it to its parent;
the pair records the child first. There are exactly n-1 such edges. -/
noncomputable def ParentArray.edges {n : Nat} (par : ParentArray n) : List (Fin n × Fin n) :=
  (nonRoots n).map (fun i => (i, par.parent i))

/-- Natural absolute difference, with no signed-integer convention needed. -/
def edgeLabel {n : Nat} (par : ParentArray n) (f : Fin n → Nat) (i : Fin n) : Nat :=
  (f i - f (par.parent i)) + (f (par.parent i) - f i)

/-- Explicit boundedness, injectivity, and surjectivity on the given domain. -/
def BijectionOn {α : Type} (xs : List α) (f : α → Nat) (ys : List Nat) : Prop :=
  (∀ x, x ∈ xs → f x ∈ ys) ∧
  (∀ x, x ∈ xs → ∀ z, z ∈ xs → f x = f z → x = z) ∧
  (∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ f x = y)

/-- Vertex labels are exactly 0,...,n-1, once each; the n-1 edge differences
are exactly 1,...,n-1, once each. For n=0 both domains and ranges are empty. -/
def IsGracefulLabeling {n : Nat} (par : ParentArray n) (f : Fin n → Nat) : Prop :=
  BijectionOn (List.finRange n) f (List.range n) ∧
  BijectionOn (nonRoots n) (edgeLabel par f) ((List.range (n - 1)).map (· + 1))

def TreeIsGraceful {n : Nat} (par : ParentArray n) : Prop :=
  ∃ f, IsGracefulLabeling par f

end SchneewolfMath.Graceful
