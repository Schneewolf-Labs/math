import SchneewolfMath.Graceful.Iso
import SchneewolfMath.Graceful.Enumeration

namespace SchneewolfMath.Graceful

deriving instance DecidableEq for ParentArray

/-- Executable undirected adjacency, without scanning the edge list. -/
def adjB {n : Nat} (p : ParentArray n) (a b : Fin n) : Bool :=
  (a.val != 0 && p.parent a == b) || (b.val != 0 && p.parent b == a)

/-- Vertex degree, used only to prune impossible partial maps. -/
noncomputable def degree {n : Nat} (p : ParentArray n) (a : Fin n) : Nat :=
  (List.finRange n).countP (adjB p a)

/-- Validate a complete map independently of the search that produced it. -/
noncomputable def checkIsoMap {n : Nat} (p q : ParentArray n) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun a =>
    (List.finRange n).all (fun b =>
      ((a == b) == (f a == f b)) && (adjB p a b == adjB q (f a) (f b)))) &&
  (List.finRange n).all (fun b => (List.finRange n).any (fun a => f a == b))

/-- Extend a partial map, rejecting a branch as soon as equality or adjacency
among assigned vertices disagrees. Structural recursion on the remaining vertices. -/
noncomputable def isoMaps {n : Nat} (p q : ParentArray n) (done : List (Fin n)) :
    List (Fin n) → (Fin n → Fin n) → List (Fin n → Fin n)
  | [], f => [f]
  | a :: todo, f => (List.finRange n).flatMap fun b =>
      if degree p a == degree q b && done.all (fun j => ((a == j) == (b == f j)) && (adjB p a j == adjB q b (f j)))
      then isoMaps p q (a :: done) todo (fun i => if i = a then b else f i)
      else []

noncomputable def isoTest {n : Nat} (p q : ParentArray n) : Bool :=
  (isoMaps p q [] (List.finRange n) id).any (checkIsoMap p q)

/-- Keep the earliest member of each class in enumeration order, deleting its
class before recursing. Fuel makes the definition structurally recursive. -/
noncomputable def classReps {n : Nat} : Nat → List (ParentArray n) → List (ParentArray n)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, p :: ps => p :: classReps fuel (ps.filter (fun q => !isoTest p q))

noncomputable def canonicalArrays (n : Nat) : List (ParentArray n) :=
  classReps (allParentArrays n).length (allParentArrays n)

/-- The first representative is the least in structural enumeration order. -/
noncomputable def canon {n : Nat} (p : ParentArray n) : ParentArray n :=
  ((canonicalArrays n).find? (fun q => isoTest p q)).getD p

def IsCanonical {n : Nat} (p : ParentArray n) : Prop := canon p = p

end SchneewolfMath.Graceful
