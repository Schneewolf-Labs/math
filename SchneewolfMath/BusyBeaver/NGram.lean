import SchneewolfMath.BusyBeaver.TNF

namespace SchneewolfMath.BusyBeaver

/-- Ghost information: the last two state/read-symbol pairs seen at this cell.
Only `bit` affects the trusted machine's execution. -/
structure HistorySymbol where
  bit : Bool
  recent : Nat
  older : Nat
  deriving DecidableEq

abbrev Gram := HistorySymbol × HistorySymbol × HistorySymbol

def historyBlank : HistorySymbol := ⟨false, 0, 0⟩
def historyWrite {n : Nat} (q : Fin n) (s : HistorySymbol) (w : Bool) : HistorySymbol :=
  ⟨w, 2 * q.val + (if s.bit then 2 else 1), s.recent⟩

structure HistoryConfig (n : Nat) where
  state : Option (Fin n)
  head : Int
  tape : Int → HistorySymbol

noncomputable def HistoryConfig.decode {n : Nat} (c : HistoryConfig n) : Config n :=
  ⟨c.state, c.head, fun p => (c.tape p).bit⟩

def leftGram (t : Int → HistorySymbol) (p : Int) : Gram := (t p, t (p-1), t (p-2))
def rightGram (t : Int → HistorySymbol) (p : Int) : Gram := (t p, t (p+1), t (p+2))

structure NGramLocal (n : Nat) where
  state : Fin n
  here : HistorySymbol
  left : Gram
  right : Gram
  deriving DecidableEq

structure NGramCertificate (n : Nat) where
  left : List Gram
  right : List Gram
  configs : List (NGramLocal n)

def NGramMatches {n : Nat} (S : NGramCertificate n) (c : HistoryConfig n) : Prop :=
  (∃ q, c.state = some q ∧
    NGramLocal.mk q (c.tape c.head) (leftGram c.tape (c.head-1))
      (rightGram c.tape (c.head+1)) ∈ S.configs) ∧
  (∀ p, p ≤ c.head-2 → leftGram c.tape p ∈ S.left) ∧
  (∀ p, c.head+2 ≤ p → rightGram c.tape p ∈ S.right)

noncomputable def checkNGramLocal {n : Nat} (M : Machine n) (S : NGramCertificate n)
    (a : NGramLocal n) : Bool :=
  let (w, d, target) := M a.state a.here.bit
  match target with
  | none => false
  | some q =>
    let w := historyWrite a.state a.here w
    match d with
    | .L => decide (a.right ∈ S.right) && every (fun l =>
      if a.left.2.1 = l.1 ∧ a.left.2.2 = l.2.1 then
        decide (NGramLocal.mk q a.left.1 l (w, a.right.1, a.right.2.1) ∈ S.configs)
      else true) S.left
    | .R => decide (a.left ∈ S.left) && every (fun r =>
      if a.right.2.1 = r.1 ∧ a.right.2.2 = r.2.1 then
        decide (NGramLocal.mk q a.right.1 (w, a.left.1, a.left.2.1) r ∈ S.configs)
      else true) S.right

noncomputable def checkNGramClosed {n : Nat} (M : Machine n) (S : NGramCertificate n) : Bool :=
  every (checkNGramLocal M S) S.configs

/-- Local overlap checks preserve the global languages of left/right 3-grams. -/
theorem checkNGramClosed_successor {n : Nat} (M : Machine n) (S : NGramCertificate n)
    (h : checkNGramClosed M S = true) (c : HistoryConfig n) (hc : NGramMatches S c) :
    ∃ e, step M c.decode = some e.decode ∧ NGramMatches S e := by
  obtain ⟨⟨q, hq, ha⟩, hl, hr⟩ := hc
  have hh := every_sound _ _ h _ ha
  generalize hm : M q (c.tape c.head).bit = act at hh
  rcases act with ⟨w, dir, target⟩
  cases ht : target with
  | none => simp [checkNGramLocal, hm, ht] at hh
  | some next =>
    let written := historyWrite q (c.tape c.head) w
    let tape := fun p => if p = c.head then written else c.tape p
    cases dir with
    | L =>
      simp only [checkNGramLocal, hm, ht, Bool.and_eq_true, decide_eq_true_eq] at hh
      have hg := hl (c.head-2) (by omega)
      have hnext := every_sound _ _ hh.2 _ hg
      have hover : (leftGram c.tape (c.head-1)).2.1 = (leftGram c.tape (c.head-2)).1 ∧
          (leftGram c.tape (c.head-1)).2.2 = (leftGram c.tape (c.head-2)).2.1 := by
        simp only [leftGram]
        constructor <;> congr 1 <;> omega
      simp only [hover, and_self, ↓reduceIte, decide_eq_true_eq] at hnext
      refine ⟨⟨some next, c.head-1, tape⟩, ?_, ?_⟩
      · simp only [step, HistoryConfig.decode, hq, hm, ht, move]
        have htape : (fun p => if p = c.head then w else (c.tape p).bit) =
            (fun p => (tape p).bit) := by
          funext p
          dsimp [tape]
          split <;> rfl
        rw [htape]
      · refine ⟨⟨next, rfl, ?_⟩, ?_, ?_⟩
        · simpa [tape, written, leftGram, rightGram,
              show c.head+1+1 = c.head+2 by omega,
              show c.head-1-1 = c.head-2 by omega,
              show c.head-1-1 = c.head-2 by omega,
              show c.head-1-1-1 = c.head-2-1 by omega,
              show c.head-1-1-2 = c.head-2-2 by omega,
              show c.head-1+1 = c.head by omega,
              show c.head+1-1 = c.head by omega,
              show c.head-1 ≠ c.head by omega,
              show c.head-2 ≠ c.head by omega,
              show c.head-2-1 ≠ c.head by omega,
              show c.head-2-2 ≠ c.head by omega,
              show c.head+1 ≠ c.head by omega,
              show c.head+2 ≠ c.head by omega] using hnext
        · intro p hp
          dsimp only at hp ⊢
          have h0 : p ≠ c.head := by omega
          have h1 : p-1 ≠ c.head := by omega
          have h2 : p-2 ≠ c.head := by omega
          simpa only [leftGram, tape, h0, h1, h2, if_false] using hl p (by omega)
        · intro p hp
          dsimp only at hp ⊢
          have h0 : p ≠ c.head := by omega
          have h1 : p+1 ≠ c.head := by omega
          have h2 : p+2 ≠ c.head := by omega
          by_cases he : p = c.head+1
          · subst p
            simpa only [rightGram, tape, h0, h1, h2, if_false] using hh.1
          · simpa only [rightGram, tape, h0, h1, h2, if_false] using hr p (by omega)
    | R =>
      simp only [checkNGramLocal, hm, ht, Bool.and_eq_true, decide_eq_true_eq] at hh
      have hg := hr (c.head+2) (by omega)
      have hnext := every_sound _ _ hh.2 _ hg
      have hover : (rightGram c.tape (c.head+1)).2.1 = (rightGram c.tape (c.head+2)).1 ∧
          (rightGram c.tape (c.head+1)).2.2 = (rightGram c.tape (c.head+2)).2.1 := by
        simp only [rightGram]
        constructor <;> congr 1 <;> omega
      simp only [hover, and_self, ↓reduceIte, decide_eq_true_eq] at hnext
      refine ⟨⟨some next, c.head+1, tape⟩, ?_, ?_⟩
      · simp only [step, HistoryConfig.decode, hq, hm, ht, move]
        have htape : (fun p => if p = c.head then w else (c.tape p).bit) =
            (fun p => (tape p).bit) := by
          funext p
          dsimp [tape]
          split <;> rfl
        rw [htape]
      · refine ⟨⟨next, rfl, ?_⟩, ?_, ?_⟩
        · simpa [tape, written, leftGram, rightGram,
              show c.head+1+1 = c.head+2 by omega,
              show c.head-1-1 = c.head-2 by omega,
              show c.head+1+1 = c.head+2 by omega,
              show c.head+1+1+1 = c.head+2+1 by omega,
              show c.head+1+1+2 = c.head+2+2 by omega,
              show c.head+1-1 = c.head by omega,
              show c.head-1+1 = c.head by omega,
              show c.head+1 ≠ c.head by omega,
              show c.head+2 ≠ c.head by omega,
              show c.head+2+1 ≠ c.head by omega,
              show c.head+2+2 ≠ c.head by omega,
              show c.head-1 ≠ c.head by omega,
              show c.head-2 ≠ c.head by omega] using hnext
        · intro p hp
          dsimp only at hp ⊢
          have h0 : p ≠ c.head := by omega
          have h1 : p-1 ≠ c.head := by omega
          have h2 : p-2 ≠ c.head := by omega
          by_cases he : p = c.head-1
          · subst p
            simpa only [leftGram, tape, h0, h1, h2, if_false] using hh.1
          · simpa only [leftGram, tape, h0, h1, h2, if_false] using hl p (by omega)
        · intro p hp
          dsimp only at hp ⊢
          have h0 : p ≠ c.head := by omega
          have h1 : p+1 ≠ c.head := by omega
          have h2 : p+2 ≠ c.head := by omega
          simpa only [rightGram, tape, h0, h1, h2, if_false] using hr p (by omega)

def blankGram : Gram := (historyBlank, historyBlank, historyBlank)

def ngramInitial {n : Nat} [NeZero n] : NGramLocal n :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, historyBlank, blankGram, blankGram⟩

noncomputable def checkNGram {n : Nat} [NeZero n] (M : Machine n)
    (S : NGramCertificate n) : Bool :=
  decide (ngramInitial ∈ S.configs) && decide (blankGram ∈ S.left) &&
  decide (blankGram ∈ S.right) && checkNGramClosed M S

theorem checkNGram_neverHalts {n : Nat} [NeZero n] (M : Machine n)
    (S : NGramCertificate n) (h : checkNGram M S = true) : ∀ k, ¬ HaltsIn M k := by
  simp only [checkNGram, Bool.and_eq_true, decide_eq_true_eq] at h
  apply invariant_neverHalts M (fun c => ∃ g : HistoryConfig n, g.decode = c ∧ NGramMatches S g)
  · intro c hc
    obtain ⟨g, he, ⟨⟨q, hq, _⟩, _⟩⟩ := hc
    subst c
    change g.state ≠ none
    rw [hq]
    exact Option.noConfusion
  · intro c d hc hs
    obtain ⟨g, he, hg⟩ := hc
    subst c
    obtain ⟨e, he, hh⟩ := checkNGramClosed_successor M S h.2 g hg
    exact ⟨e, Option.some.inj (he.symm.trans hs), hh⟩
  · refine ⟨⟨initial.state, 0, fun _ => historyBlank⟩, rfl, ?_⟩
    refine ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, rfl, h.1.1.1⟩, ?_, ?_⟩
    · intro p hp; exact h.1.1.2
    · intro p hp; exact h.1.2

/-- Balanced lookup is only a certificate supplier, never a trusted verdict. -/
inductive CertificateDB where
  | empty
  | node (key : Nat) (cert : NGramCertificate 3) (left right : CertificateDB)

def CertificateDB.lookup : CertificateDB → Nat → NGramCertificate 3
  | .empty, _ => ⟨[], [], []⟩
  | .node key cert left right, k =>
    if k = key then cert else if k < key then left.lookup k else right.lookup k

end SchneewolfMath.BusyBeaver
