import SchneewolfMath.Graceful.Defs

namespace SchneewolfMath.Graceful

/-- An explicit permutation, including its inverse. No graph library is used. -/
structure VertexPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace VertexPerm

-- Skip unused compiler specializations of proof fields; all definitions remain
-- reducible by the kernel. This also keeps the declaration census free of
-- compiler-generated proof placeholders.

noncomputable def refl (n : Nat) : VertexPerm n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
noncomputable def symm {n : Nat} (s : VertexPerm n) : VertexPerm n :=
  ⟨s.invFun, s.toFun, s.right_inv, s.left_inv⟩
noncomputable def trans {n : Nat} (s t : VertexPerm n) : VertexPerm n :=
  ⟨fun i => t.toFun (s.toFun i), fun i => s.invFun (t.invFun i),
    fun i => by simp [t.left_inv, s.left_inv],
    fun i => by simp [s.right_inv, t.right_inv]⟩
theorem injective {n : Nat} (s : VertexPerm n) {i j : Fin n}
    (h : s.toFun i = s.toFun j) : i = j := by
  have := congrArg s.invFun h
  simpa only [s.left_inv] using this

end VertexPerm

/-- Equality of unordered endpoint pairs. -/
def SameEdge {α : Type} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Membership in the undirected edge set of a parent array. -/
def Adj {n : Nat} (p : ParentArray n) (a b : Fin n) : Prop :=
  ∃ i, i ∈ nonRoots n ∧ SameEdge a b i (p.parent i)

/-- A vertex permutation mapping the entire undirected edge set in both directions. -/
def Iso {n : Nat} (p q : ParentArray n) : Prop :=
  ∃ s : VertexPerm n, ∀ a b, Adj p a b ↔ Adj q (s.toFun a) (s.toFun b)

theorem Iso.refl {n : Nat} (p : ParentArray n) : Iso p p :=
  ⟨VertexPerm.refl n, fun _ _ => Iff.rfl⟩

theorem Iso.symm {n : Nat} {p q : ParentArray n} (h : Iso p q) : Iso q p := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s.symm, fun a b => ?_⟩
  simpa only [VertexPerm.symm, s.right_inv] using (hs (s.invFun a) (s.invFun b)).symm

theorem Iso.trans {n : Nat} {p q r : ParentArray n} (h : Iso p q) (k : Iso q r) :
    Iso p r := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  exact ⟨s.trans t, fun a b => (hs a b).trans (ht _ _)⟩

theorem iso_equivalence (n : Nat) : Equivalence (@Iso n) :=
  ⟨Iso.refl, Iso.symm, Iso.trans⟩

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simp only [List.finRange, List.mem_ofFn]; exact ⟨i, rfl⟩

theorem mem_nonRoots {n : Nat} (i : Fin n) : i ∈ nonRoots n ↔ 0 < i.val := by
  simp [nonRoots, mem_finRange, Nat.pos_iff_ne_zero]

theorem parent_edge_unique {n : Nat} (p : ParentArray n) {i j : Fin n}
    (hi : i ∈ nonRoots n) (hj : j ∈ nonRoots n)
    (h : SameEdge i (p.parent i) j (p.parent j)) : i = j := by
  rcases h with ⟨h, _⟩ | ⟨h, k⟩
  · exact h
  · have hpi := p.parent_lt i ((mem_nonRoots i).mp hi)
    have hpj := p.parent_lt j ((mem_nonRoots j).mp hj)
    have := congrArg Fin.val h
    have := congrArg Fin.val k
    omega

private theorem mapped_label {n : Nat} {p q : ParentArray n}
    (s : VertexPerm n) (f : Fin n → Nat) {i j : Fin n}
    (h : SameEdge (s.toFun i) (s.toFun (p.parent i)) j (q.parent j)) :
    edgeLabel p (fun v => f (s.toFun v)) i = edgeLabel q f j := by
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · simp only [edgeLabel, h, k]
  · simp only [edgeLabel, h, k, Nat.add_comm]

private theorem mapped_unique {n : Nat} {p q : ParentArray n}
    (s : VertexPerm n) {i k j : Fin n} (hi : i ∈ nonRoots n) (hk : k ∈ nonRoots n)
    (h : SameEdge (s.toFun i) (s.toFun (p.parent i)) j (q.parent j))
    (g : SameEdge (s.toFun k) (s.toFun (p.parent k)) j (q.parent j)) : i = k := by
  apply parent_edge_unique p hi hk
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases g with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact Or.inl ⟨s.injective (h.trans g.symm), s.injective (h'.trans g'.symm)⟩
  · exact Or.inr ⟨s.injective (h.trans g'.symm), s.injective (h'.trans g.symm)⟩
  · exact Or.inr ⟨s.injective (h.trans g'.symm), s.injective (h'.trans g.symm)⟩
  · exact Or.inl ⟨s.injective (h.trans g.symm), s.injective (h'.trans g'.symm)⟩

/-- Pull a graceful labeling back along the vertex permutation. -/
theorem IsGracefulLabeling.pullback {n : Nat} {p q : ParentArray n}
    (s : VertexPerm n)
    (hs : ∀ a b, Adj p a b ↔ Adj q (s.toFun a) (s.toFun b))
    {f : Fin n → Nat} (hf : IsGracefulLabeling q f) :
    IsGracefulLabeling p (fun v => f (s.toFun v)) := by
  obtain ⟨⟨vb, vi, vs⟩, ⟨eb, ei, es⟩⟩ := hf
  have image : ∀ i, i ∈ nonRoots n → ∃ j, j ∈ nonRoots n ∧
      SameEdge (s.toFun i) (s.toFun (p.parent i)) j (q.parent j) := by
    intro i hi
    exact (hs _ _).mp ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i _; exact vb _ (mem_finRange _)
  · intro i _ k _ h; exact s.injective (vi _ (mem_finRange _) _ (mem_finRange _) h)
  · intro y hy
    obtain ⟨i, _, hi⟩ := vs y hy
    exact ⟨s.invFun i, mem_finRange _, by simpa only [s.right_inv] using hi⟩
  · intro i hi
    obtain ⟨j, hj, hij⟩ := image i hi
    rw [mapped_label s f hij]
    exact eb j hj
  · intro i hi k hk heq
    obtain ⟨j, hj, hij⟩ := image i hi
    obtain ⟨l, hl, hkl⟩ := image k hk
    rw [mapped_label s f hij, mapped_label s f hkl] at heq
    have h := ei j hj l hl heq
    subst l
    exact mapped_unique s hi hk hij hkl
  · intro y hy
    obtain ⟨j, hj, hlabel⟩ := es y hy
    have hq : Adj q j (q.parent j) := ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
    have hp : Adj p (s.invFun j) (s.invFun (q.parent j)) :=
      (hs _ _).mpr (by simpa only [s.right_inv] using hq)
    obtain ⟨i, hi, hij⟩ := hp
    refine ⟨i, hi, ?_⟩
    rw [← hlabel]
    apply mapped_label s f
    rcases hij with ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl ⟨by rw [← h, s.right_inv], by rw [← k, s.right_inv]⟩
    · exact Or.inr ⟨by rw [← k, s.right_inv], by rw [← h, s.right_inv]⟩

/-- Gracefulness depends only on the undirected isomorphism class. -/
theorem treeIsGraceful_iso_iff {n : Nat} {p q : ParentArray n} (h : Iso p q) :
    TreeIsGraceful p ↔ TreeIsGraceful q := by
  constructor
  · obtain ⟨s, hs⟩ := h.symm
    rintro ⟨f, hf⟩
    exact ⟨_, hf.pullback s hs⟩
  · obtain ⟨s, hs⟩ := h
    rintro ⟨f, hf⟩
    exact ⟨_, hf.pullback s hs⟩

end SchneewolfMath.Graceful
