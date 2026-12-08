import SchneewolfMath.Graceful.Enumeration

namespace SchneewolfMath.Graceful

/-- All loops are structural recursion on finite lists. `noncomputable` skips
unused compiler specializations; these definitions remain kernel-reducible. -/
noncomputable def checkBijection {α : Type} [DecidableEq α]
    (xs : List α) (f : α → Nat) (ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains (f x)) &&
  (xs.all (fun x => xs.all (fun z => decide (f x = f z → x = z))) &&
  ys.all (fun y => xs.any (fun x => f x == y)))

theorem checkBijection_iff {α : Type} [DecidableEq α]
    (xs : List α) (f : α → Nat) (ys : List Nat) :
    checkBijection xs f ys = true ↔ BijectionOn xs f ys := by
  simp only [checkBijection, BijectionOn, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.contains_iff, decide_eq_true_eq, beq_iff_eq]

noncomputable def checkGraceful {n : Nat} (par : ParentArray n) (f : Fin n → Nat) : Bool :=
  checkBijection (List.finRange n) f (List.range n) &&
  checkBijection (nonRoots n) (edgeLabel par f) ((List.range (n - 1)).map (· + 1))

theorem checkGraceful_iff {n : Nat} (par : ParentArray n) (f : Fin n → Nat) :
    checkGraceful par f = true ↔ IsGracefulLabeling par f := by
  simp only [checkGraceful, Bool.and_eq_true, checkBijection_iff, IsGracefulLabeling]

theorem checkGraceful_sound {n : Nat} (par : ParentArray n) (f : Fin n → Nat)
    (h : checkGraceful par f = true) : IsGracefulLabeling par f :=
  (checkGraceful_iff par f).mp h

theorem treeIsGraceful_of_check {n : Nat} (par : ParentArray n) (f : Fin n → Nat)
    (h : checkGraceful par f = true) : TreeIsGraceful par :=
  ⟨f, checkGraceful_sound par f h⟩

/-- Each generated row stores a parent-code literal and a vertex-label literal. -/
abbrev Certificate := List Nat × List Nat

/-- Check one row per enumerated array, in order, including exact row count.
The actual enumerated array is passed to the graceful checker. The key and
length checks additionally reject malformed or reordered certificate data. -/
noncomputable def checkCertificates {n : Nat} : List (ParentArray n) → List Certificate → Bool
  | [], [] => true
  | par :: pars, (key, labels) :: certs =>
      key == par.code && labels.length == n &&
      checkGraceful par (fun i => labels.getD i.val 0) && checkCertificates pars certs
  | _, _ => false

theorem checkCertificates_sound {n : Nat} (pars : List (ParentArray n))
    (certs : List Certificate) (h : checkCertificates pars certs = true) :
    ∀ par, par ∈ pars → TreeIsGraceful par := by
  induction pars generalizing certs with
  | nil => simp
  | cons par pars ih =>
    cases certs with
    | nil => simp [checkCertificates] at h
    | cons cert certs =>
      rcases cert with ⟨key, labels⟩
      simp only [checkCertificates, Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact treeIsGraceful_of_check _ _ h.1.2
      · exact ih certs h.2 p hp

/-- A checked finite table covers every parent array, by the general lemma. -/
theorem allTrees_graceful_of_check (n : Nat) (certs : List Certificate)
    (h : checkCertificates (allParentArrays n) certs = true) :
    ∀ par : ParentArray n, TreeIsGraceful par :=
  fun par => checkCertificates_sound _ _ h par (allParentArrays_complete par)

end SchneewolfMath.Graceful
