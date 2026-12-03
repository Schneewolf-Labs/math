import SchneewolfMath.BusyBeaver.TNF

namespace SchneewolfMath.BusyBeaver.GhostNGram

/-- Arbitrary certificate-supplied ghost symbols; only parity is observable. -/
def bit (s : Nat) : Bool := decide (s % 2 = 1)
def tail (s : Nat → Nat) : Nat → Nat := fun i => s (i + 1)
def push (v : Nat) (s : Nat → Nat) : Nat → Nat
  | 0 => v
  | i + 1 => s i

def window : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | k + 1, s => s 0 :: window k (tail s)

theorem window_take (k : Nat) (s : Nat → Nat) :
    (window (k + 1) s).take k = window k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [window, List.take_succ_cons] using congrArg (List.cons (s 0)) (ih (tail s))

theorem window_head (k : Nat) (s : Nat → Nat) : (window (k + 1) s).headD 0 = s 0 := rfl

theorem window_push (k : Nat) (v : Nat) (s : Nat → Nat) :
    window (k + 1) (push v s) = v :: window k s := rfl

structure Local (n : Nat) where
  state : Fin n
  here : Nat
  left : List Nat
  right : List Nat
  written : Nat

/-- Balanced search is only an acceleration. Every positive lookup checks the
entire local configuration, so no ordering or hash injectivity is trusted. -/
inductive LocalTree (n : Nat) where
  | empty
  | node (entry : Local n) (left right : LocalTree n)

def LocalTree.values {n : Nat} : LocalTree n → List (Local n)
  | .empty => []
  | .node a l r => a :: (l.values ++ r.values)

noncomputable def localKey {n : Nat} (q : Fin n) (here : Nat) (left right : List Nat) : Nat :=
  (here :: (left ++ right)).foldl (fun a b => a * 65537 + b) q.val

noncomputable def treeHas {n : Nat} (q : Fin n) (here : Nat) (left right : List Nat) : LocalTree n → Bool
  | .empty => false
  | .node a l r =>
    if a.state = q ∧ a.here = here ∧ a.left = left ∧ a.right = right then true
    else if localKey q here left right < localKey a.state a.here a.left a.right then
      treeHas q here left right l else treeHas q here left right r

theorem treeHas_sound {n : Nat} (q : Fin n) (here : Nat) (left right : List Nat)
    (t : LocalTree n) (h : treeHas q here left right t = true) :
    ∃ written, Local.mk q here left right written ∈ t.values := by
  induction t with
  | empty => simp [treeHas] at h
  | node a l r il ir =>
    simp only [treeHas] at h
    split at h
    · obtain ⟨hq,hh,hl,hr⟩ := ‹a.state = q ∧ a.here = here ∧ a.left = left ∧ a.right = right›
      cases a with
      | mk aq ah al ar written =>
        cases hq; cases hh; cases hl; cases hr
        exact ⟨written, by simp [LocalTree.values]⟩
    · split at h
      · obtain ⟨w,hw⟩ := il h
        exact ⟨w, by simp [LocalTree.values, hw]⟩
      · obtain ⟨w,hw⟩ := ir h
        exact ⟨w, by simp [LocalTree.values, hw]⟩

structure Certificate (n : Nat) where
  left : List (List Nat)
  right : List (List Nat)
  configs : LocalTree n

noncomputable def hasLocal {n : Nat} (S : Certificate n) (q : Fin n)
    (here : Nat) (left right : List Nat) : Bool := treeHas q here left right S.configs

theorem hasLocal_sound {n : Nat} (S : Certificate n) (q : Fin n)
    (here : Nat) (left right : List Nat) (h : hasLocal S q here left right = true) :
    ∃ written, Local.mk q here left right written ∈ S.configs.values :=
  treeHas_sound q here left right S.configs h

noncomputable def checkLocal {n : Nat} (M : Machine n) (S : Certificate n)
    (width : Nat) (a : Local n) : Bool :=
  let (w, d, target) := M a.state (bit a.here)
  decide (bit a.written = w) && match target with
  | none => false
  | some q => match d with
    | .L => decide (a.right ∈ S.right) && every (fun g =>
        if a.left.tail = g.take width then
          hasLocal S q (a.left.headD 0) g (a.written :: a.right.take width) else true) S.left
    | .R => decide (a.left ∈ S.left) && every (fun g =>
        if a.right.tail = g.take width then
          hasLocal S q (a.right.headD 0) (a.written :: a.left.take width) g else true) S.right

/-- A full infinite tape is represented, without truncating either tail. -/
def Matches {n : Nat} (S : Certificate n) (width : Nat) (c : Config n) : Prop :=
  ∃ (q : Fin n) (here : Nat) (l r : Nat → Nat),
    c.state = some q ∧ bit here = c.tape c.head ∧
    (∀ i : Nat, bit (l i) = c.tape (c.head - (i + 1 : Nat))) ∧
    (∀ i : Nat, bit (r i) = c.tape (c.head + (i + 1 : Nat))) ∧
    (∃ written, Local.mk q here (window (width + 1) l) (window (width + 1) r) written ∈ S.configs.values) ∧
    (∀ i, window (width + 1) (fun j => l (j + (i + 1))) ∈ S.left) ∧
    (∀ i, window (width + 1) (fun j => r (j + (i + 1))) ∈ S.right)

noncomputable def checkClosed {n : Nat} (M : Machine n) (S : Certificate n) (width : Nat) : Bool :=
  every (checkLocal M S width) S.configs.values

theorem closed_successor {n : Nat} (M : Machine n) (S : Certificate n) (width : Nat)
    (closed : checkClosed M S width = true) (c : Config n) (hc : Matches S width c) :
    ∃ e, step M c = some e ∧ Matches S width e := by
  obtain ⟨q, here, l, r, hq, hh, hl, hr, ⟨written, hm⟩, fl, fr⟩ := hc
  have hc := every_sound _ _ closed _ hm
  generalize ha : M q (bit here) = act at hc
  obtain ⟨w, d, target⟩ := act
  cases target with
  | none => simp [checkLocal, ha] at hc
  | some next =>
    cases d with
    | L =>
      simp only [checkLocal, ha, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hw, hp, hc⟩ := hc
      have hn := every_sound _ _ hc _ (fl 0)
      have overlap : (window (width + 1) l).tail =
          (window (width + 1) (fun j => l (j + (0 + 1)))).take width := by
        simpa only [window, List.tail_cons] using (window_take width (tail l)).symm
      rw [if_pos overlap] at hn
      simp only [window_head] at hn
      have hn := hasLocal_sound _ _ _ _ _ hn
      let tape := fun p => if p = c.head then w else c.tape p
      refine ⟨⟨some next, c.head - 1, tape⟩, ?_, ?_⟩
      · simp only [step, hq, ← hh, ha, move, tape]
      · refine ⟨next, l 0, tail l, push written r, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [tape, show c.head - 1 ≠ c.head by omega] using hl 0
        · intro i
          have hpos : c.head - 1 - (i + 1 : Nat) = c.head - (i + 1 + 1 : Nat) := by omega
          simpa only [tape, tail, hpos, if_neg (show c.head - (i + 1 + 1 : Nat) ≠ c.head by omega)] using hl (i + 1)
        · intro i
          cases i with
          | zero => simpa [push, tape] using hw
          | succ i =>
            have hpos : c.head - 1 + (i + 1 + 1 : Nat) = c.head + (i + 1 : Nat) := by omega
            simpa only [push, tape, hpos, if_neg (show c.head + (i + 1 : Nat) ≠ c.head by omega)] using hr i
        · simpa only [window_take, window_push] using hn
        · intro i
          have he : (fun j => tail l (j + (i + 1))) = (fun j => l (j + (i + 1 + 1))) := by
            funext j; simp [tail, Nat.add_assoc]
          simpa only [he] using fl (i + 1)
        · intro i
          cases i with
          | zero => simpa only [Nat.zero_add, Nat.add_zero, push] using hp
          | succ i => simpa only [Nat.add_succ, push] using fr i
    | R =>
      simp only [checkLocal, ha, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hw, hp, hc⟩ := hc
      have hn := every_sound _ _ hc _ (fr 0)
      have overlap : (window (width + 1) r).tail =
          (window (width + 1) (fun j => r (j + (0 + 1)))).take width := by
        simpa only [window, List.tail_cons] using (window_take width (tail r)).symm
      rw [if_pos overlap] at hn
      simp only [window_head] at hn
      have hn := hasLocal_sound _ _ _ _ _ hn
      let tape := fun p => if p = c.head then w else c.tape p
      refine ⟨⟨some next, c.head + 1, tape⟩, ?_, ?_⟩
      · simp only [step, hq, ← hh, ha, move, tape]
      · refine ⟨next, r 0, push written l, tail r, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [tape, show c.head + 1 ≠ c.head by omega] using hr 0
        · intro i
          cases i with
          | zero => simpa [push, tape] using hw
          | succ i =>
            have hpos : c.head + 1 - (i + 1 + 1 : Nat) = c.head - (i + 1 : Nat) := by omega
            simpa only [push, tape, hpos, if_neg (show c.head - (i + 1 : Nat) ≠ c.head by omega)] using hl i
        · intro i
          have hpos : c.head + 1 + (i + 1 : Nat) = c.head + (i + 1 + 1 : Nat) := by omega
          simpa only [tape, tail, hpos, if_neg (show c.head + (i + 1 + 1 : Nat) ≠ c.head by omega)] using hr (i + 1)
        · simpa only [window_take, window_push] using hn
        · intro i
          cases i with
          | zero => simpa only [Nat.zero_add, Nat.add_zero, push] using hp
          | succ i => simpa only [Nat.add_succ, push] using fl i
        · intro i
          have he : (fun j => tail r (j + (i + 1))) = (fun j => r (j + (i + 1 + 1))) := by
            funext j; simp [tail, Nat.add_assoc]
          simpa only [he] using fr (i + 1)

noncomputable def check {n : Nat} [NeZero n] (M : Machine n) (S : Certificate n) (width : Nat) : Bool :=
  let zero := window (width + 1) (fun _ => 0)
  hasLocal S 0 0 zero zero && decide (zero ∈ S.left) && decide (zero ∈ S.right) && checkClosed M S width

theorem check_neverHalts {n : Nat} [NeZero n] (M : Machine n) (S : Certificate n)
    (width : Nat) (h : check M S width = true) : ∀ k, ¬ HaltsIn M k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  apply invariant_neverHalts M (Matches S width)
  · intro c ⟨q, _, _, _, hq, _⟩; rw [hq]; exact Option.noConfusion
  · intro c d hc hs
    obtain ⟨e, he, hh⟩ := closed_successor M S width h.2 c hc
    cases Option.some.inj (he.symm.trans hs)
    exact hh
  · refine ⟨0, 0, fun _ => 0, fun _ => 0, ?_, rfl, fun _ => rfl, fun _ => rfl,
      hasLocal_sound _ _ _ _ _ h.1.1.1, fun _ => h.1.1.2, fun _ => h.1.2⟩
    change some ⟨0, _⟩ = some (0 : Fin n)
    congr 1

end SchneewolfMath.BusyBeaver.GhostNGram
