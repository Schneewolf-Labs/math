/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Counterexample to Written on the Wall II, Conjecture 399c.
The four definitions and the decidability instance below are copied verbatim
from google-deepmind/formal-conjectures, with source locations attached.
There are no deviations from those definitions.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean:124
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean:127
instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean:132
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

namespace SimpleGraph
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean:43
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

-- Source: FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Independence.lean:40
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end SimpleGraph

open SimpleGraph

namespace Counterexample399c

-- The supplied 11-vertex graph, encoded by its adjacency lists.
def adjB (u v : Fin 11) : Bool :=
  match u.val with
  | 0 => v.val == 4 || v.val == 5 || v.val == 6 || v.val == 7 || v.val == 8 || v.val == 9 || v.val == 10
  | 1 => v.val == 5 || v.val == 6 || v.val == 10
  | 2 => v.val == 7 || v.val == 8 || v.val == 9
  | 3 => v.val == 9
  | 4 => v.val == 0 || v.val == 5 || v.val == 6 || v.val == 7 || v.val == 8 || v.val == 9 || v.val == 10
  | 5 => v.val == 0 || v.val == 1 || v.val == 4 || v.val == 7 || v.val == 8 || v.val == 9 || v.val == 10
  | 6 => v.val == 0 || v.val == 1 || v.val == 4 || v.val == 7 || v.val == 8 || v.val == 9
  | 7 => v.val == 0 || v.val == 2 || v.val == 4 || v.val == 5 || v.val == 6 || v.val == 8 || v.val == 10
  | 8 => v.val == 0 || v.val == 2 || v.val == 4 || v.val == 5 || v.val == 6 || v.val == 7 || v.val == 10
  | 9 => v.val == 0 || v.val == 2 || v.val == 3 || v.val == 4 || v.val == 5 || v.val == 6 || v.val == 10
  | 10 => v.val == 0 || v.val == 1 || v.val == 4 || v.val == 5 || v.val == 7 || v.val == 8 || v.val == 9
  | _ => false

def G : SimpleGraph (Fin 11) where
  Adj u v := adjB u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

-- Every vertex is at distance at most two from vertex 0.
lemma connected : G.Connected := by
  have paths : ∀ v : Fin 11, v = 0 ∨ G.Adj 0 v ∨
      ∃ w, G.Adj 0 w ∧ G.Adj w v := by decide
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).2
  refine ⟨0, fun v => ?_⟩
  rcases paths v with rfl | h | ⟨w, h₁, h₂⟩
  · exact SimpleGraph.Reachable.refl _
  · exact h.reachable
  · exact h₁.reachable.trans h₂.reachable

-- Compute the multiset, then use uniqueness of the sorted order.
lemma degrees : degreeSequence G = [1,3,3,6,7,7,7,7,7,7,7] := by
  have hm : (Finset.univ.val.map fun v : Fin 11 => G.degree v) =
      ([1,3,3,6,7,7,7,7,7,7,7] : List ℕ) := by decide
  unfold degreeSequence
  rw [hm]
  apply List.mergeSort_eq_self
  decide

lemma wp_le_four :
    ((Finset.range (Fintype.card (Fin 11) + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card (Fin 11)).sup id ≤ 4 := by
  rw [degrees]
  decide

lemma nonadjacent_neighbors : ∀ v : Fin 11, v ≠ 3 →
    ∃ a b : Fin 11, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b := by decide

lemma neighbor_three : ∀ v : Fin 11, G.Adj 3 v ↔ v = 9 := by decide

lemma local_three_le_one : indepNeighborsCard G 3 ≤ 1 := by
  classical
  have hsub : Subsingleton (G.neighborSet (3 : Fin 11)) := ⟨by
    intro a b
    apply Subtype.ext
    exact (neighbor_three a.val).mp a.property |>.trans ((neighbor_three b.val).mp b.property).symm⟩
  let := hsub
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet (3 : Fin 11))).exists_isNIndepSet_indepNum
  change (G.induce (G.neighborSet (3 : Fin 11))).indepNum ≤ 1
  rw [← hs.card_eq]
  exact Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)

lemma local_other_ge_two (v : Fin 11) (hv : v ≠ 3) : 2 ≤ indepNeighborsCard G v := by
  classical
  obtain ⟨a, b, ha, hb, hab, hn⟩ := nonadjacent_neighbors v hv
  let a' : G.neighborSet v := ⟨a, ha⟩
  let b' : G.neighborSet v := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hind : (G.induce (G.neighborSet v)).IsIndepSet
      (↑({a', b'} : Finset (G.neighborSet v))) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hn
    · exact fun h => hn h.symm
    · exact (hxy rfl).elim
  have := hind.card_le_indepNum
  simpa [indepNeighborsCard, Finset.card_pair hab'] using this

lemma min_card_le_one :
    (Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w).card ≤ 1 := by
  classical
  apply le_trans (Finset.card_le_card (t := {3}) ?_) (by simp)
  intro v hv
  simp only [Finset.mem_singleton]
  by_contra h
  have hlo := local_other_ge_two v h
  have hhi := (Finset.mem_filter.mp hv).2 3
  have := local_three_le_one
  omega

-- Kernel reduction exhausts all 2048 subsets of the vertex set.
-- The larger recursion limit accommodates the finite-set enumeration.
set_option maxRecDepth 65536 in
lemma small_not_dominating : ∀ D : Finset (Fin 11), D.card ≤ 4 → ¬ G.IsKDominating 2 D := by
  decide

lemma domination_ge_five : 5 ≤ G.kDominationNumber 2 := by
  have hne : {n | ∃ D : Finset (Fin 11), G.IsKDominating 2 D ∧ D.card = n}.Nonempty := by
    refine ⟨11, Finset.univ, ?_, ?_⟩
    · simp [IsKDominating]
    · decide
  obtain ⟨D, hD, hcard⟩ := Nat.sInf_mem hne
  change 5 ≤ sInf {n | ∃ D : Finset (Fin 11), G.IsKDominating 2 D ∧ D.card = n}
  have hlarge : ¬ D.card ≤ 4 := fun h => small_not_dominating D h hD
  omega

end Counterexample399c

open Counterexample399c

set_option maxHeartbeats 100000 in
theorem conjecture399c_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
        0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
      (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card := by
  classical
  intro h
  have hbound := h (Fin 11) G connected (by decide)
  have hwp := wp_le_four
  have hm := min_card_le_one
  have hd := domination_ge_five
  dsimp only at hbound
  have hwp' : ((((Finset.range (Fintype.card (Fin 11) + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card (Fin 11)).sup id : ℕ) : ℝ) ≤ 4 := by
    exact_mod_cast hwp
  have hm' : ((Finset.univ.filter fun v => ∀ w,
      indepNeighborsCard G v ≤ indepNeighborsCard G w).card : ℝ) ≤ 1 := by
    exact_mod_cast hm
  have hd' : (5 : ℝ) ≤ G.kDominationNumber 2 := by exact_mod_cast hd
  -- Align the generic Fintype and specialized Fin decision procedures.
  rw [Finset.filter_congr_decidable (Finset.univ : Finset (Fin 11))
    (fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w)
    (fun _ => Fintype.decidableForallFintype)] at hbound
  linarith only [hbound, hwp', hm', hd']

#print axioms conjecture399c_false
