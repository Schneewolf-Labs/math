/-
Refutation of "Written on the Wall II" (Graffiti.pc) Conjecture 399c, as formalized in
google-deepmind/formal-conjectures, `FormalConjectures/WrittenOnTheWallII/GraphConjecture399c.lean`,
by an explicit 11-vertex counterexample.

Counterexample: vertices `Fin 11`, 31 edges (adjacency lists below).
* sorted degree sequence [1,3,3,6,7,7,7,7,7,7,7], hence WP = 4;
* local independence is 1 at vertex 3 and ≥ 2 elsewhere, hence M = {3};
* 2-domination number is 5 (we prove ≥ 5);
so `5 ≤ 2/3 * 4 + 2 * 1 = 14/3` fails.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SimpleGraph

/-! ### Definitions copied verbatim from formal-conjectures (FormalConjecturesForMathlib) -/

section Copied

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean, line 124
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean, line 127
instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean, line 132
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean, line 43
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean, line 40
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end Copied

/-! ### The counterexample -/

namespace Wowii399c

/-- Adjacency lists. -/
def nbrs : Fin 11 → List ℕ
  | 0 => [4, 5, 6, 7, 8, 9, 10]
  | 1 => [5, 6, 10]
  | 2 => [7, 8, 9]
  | 3 => [9]
  | 4 => [0, 5, 6, 7, 8, 9, 10]
  | 5 => [0, 1, 4, 7, 8, 9, 10]
  | 6 => [0, 1, 4, 7, 8, 9]
  | 7 => [0, 2, 4, 5, 6, 8, 10]
  | 8 => [0, 2, 4, 5, 6, 7, 10]
  | 9 => [0, 2, 3, 4, 5, 6, 10]
  | 10 => [0, 1, 4, 5, 7, 8, 9]

def adjB (i j : Fin 11) : Bool := (nbrs i).contains j.val

theorem adjB_symm : ∀ i j : Fin 11, adjB i j = true → adjB j i = true := by decide

theorem adjB_irrefl : ∀ i : Fin 11, adjB i i = false := by decide

def G : SimpleGraph (Fin 11) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j h => adjB_symm i j h⟩
  loopless := ⟨fun i h => by simp [adjB_irrefl i] at h⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

theorem connected : G.Connected := by
  have r0 : ∀ v, G.Reachable 0 v := by
    intro v
    have a : ∀ i j : Fin 11, adjB i j = true → G.Reachable i j := fun i j h => Adj.reachable h
    fin_cases v
    · rfl
    · exact (a 0 5 rfl).trans (a 5 1 rfl)
    · exact (a 0 7 rfl).trans (a 7 2 rfl)
    · exact (a 0 9 rfl).trans (a 9 3 rfl)
    all_goals exact a _ _ rfl
  exact ⟨fun u v => (r0 u).symm.trans (r0 v)⟩

/-! #### WP ≤ 4 -/

theorem degree_multiset :
    (Finset.univ.val.map fun v : Fin 11 => G.degree v) =
      ((([1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7] : List ℕ)) : Multiset ℕ) := by
  decide +kernel

theorem degreeSequence_eq : degreeSequence G = [1, 3, 3, 6, 7, 7, 7, 7, 7, 7, 7] := by
  unfold degreeSequence
  rw [degree_multiset, Multiset.coe_sort]
  exact List.mergeSort_of_pairwise (by decide)

theorem WP_le :
    ((Finset.range (Fintype.card (Fin 11) + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card (Fin 11)).sup id ≤ 4 := by
  rw [degreeSequence_eq, Fintype.card_fin]
  decide +kernel

/-! #### M.card ≤ 1 -/

theorem two_le_indepNeighborsCard {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (v a b : α)
    (ha : H.Adj v a) (hb : H.Adj v b) (hab : a ≠ b) (hn : ¬ H.Adj a b) :
    2 ≤ indepNeighborsCard H v := by
  unfold indepNeighborsCard
  let a' : H.neighborSet v := ⟨a, ha⟩
  let b' : H.neighborSet v := ⟨b, hb⟩
  have hne : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hind : (H.induce (H.neighborSet v)).IsIndepSet (({a', b'} : Finset _) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · simpa [a', b'] using hn
    · simpa [a', b'] using fun h => hn h.symm
    · exact absurd rfl hxy
  have := hind.card_le_indepNum
  rwa [Finset.card_pair hne] at this

theorem indepNeighborsCard_three_le : indepNeighborsCard G 3 ≤ 1 := by
  unfold indepNeighborsCard
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet 3)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  calc s.card ≤ Fintype.card (G.neighborSet 3) := Finset.card_le_univ s
    _ = G.degree 3 := card_neighborSet_eq_degree G 3
    _ = 1 := by decide +kernel

theorem two_le_of_ne_three (v : Fin 11) (hv : v ≠ 3) : 2 ≤ indepNeighborsCard G v := by
  have key : ∀ a b : Fin 11, adjB v a = true → adjB v b = true → a ≠ b → adjB a b = false →
      2 ≤ indepNeighborsCard G v := fun a b ha hb hab hn =>
    two_le_indepNeighborsCard G v a b ha hb hab (by simp [G, hn])
  fin_cases v
  · exact key 6 10 rfl rfl (by decide) rfl
  · exact key 5 6 rfl rfl (by decide) rfl
  · exact key 7 9 rfl rfl (by decide) rfl
  · exact absurd rfl hv
  · exact key 6 10 rfl rfl (by decide) rfl
  · exact key 0 1 rfl rfl (by decide) rfl
  · exact key 0 1 rfl rfl (by decide) rfl
  · exact key 0 2 rfl rfl (by decide) rfl
  · exact key 0 2 rfl rfl (by decide) rfl
  · exact key 0 2 rfl rfl (by decide) rfl
  · exact key 0 1 rfl rfl (by decide) rfl

theorem M_card_le :
    (Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w).card
      ≤ 1 := by
  have hsub : (Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w)
      ⊆ {3} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_singleton]
    by_contra hne
    have h1 := two_le_of_ne_three v hne
    have h2 := hv 3
    have h3 := indepNeighborsCard_three_le
    omega
  simpa using Finset.card_le_card hsub

/-! #### γ₂ ≥ 5 -/

set_option maxHeartbeats 0 in
theorem no_small_dom :
    ∀ D ∈ (Finset.univ : Finset (Fin 11)).powersetCard 4, ¬ G.IsKDominating 2 D := by
  decide +kernel

theorem isKDominating_mono {D D' : Finset (Fin 11)} (h : D ⊆ D')
    (hD : G.IsKDominating 2 D) : G.IsKDominating 2 D' := by
  intro v hv
  exact (hD v (fun hvD => hv (h hvD))).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ h))

theorem five_le_kDominationNumber : 5 ≤ G.kDominationNumber 2 := by
  unfold kDominationNumber
  refine le_csInf ⟨_, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, rfl⟩ ?_
  rintro n ⟨D, hD, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨D', hDD', -, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ D) (n := 4) (by omega) (by simp)
  exact no_small_dom D' (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)
    (isKDominating_mono hDD' hD)

end Wowii399c

open Wowii399c in
theorem conjecture399c_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  intro h
  have h1 := h (Fin 11) Wowii399c.G Wowii399c.connected (by simp)
  have key : ∀ a b c : ℕ, a ≤ 4 → b ≤ 1 → 5 ≤ c →
      ¬ ((c : ℝ) ≤ 2 / 3 * (a : ℝ) + 2 * (b : ℝ)) := by
    intro a b c ha hb hc hh
    have ha' : (a : ℝ) ≤ 4 := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    have hc' : (5 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  exact key _ _ _ WP_le M_card_le five_le_kDominationNumber h1

end SimpleGraph

#print axioms SimpleGraph.conjecture399c_false
