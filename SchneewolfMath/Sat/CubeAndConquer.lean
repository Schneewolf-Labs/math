import SchneewolfMath.Sat.RupChecker

namespace SchneewolfMath.Sat

/-- A conjunction of literals; no consistency or distinctness assumption. -/
abbrev Cube := List Lit

def Cube.Holds (a : Assignment) (cube : Cube) : Prop :=
  ∀ l ∈ cube, Lit.Holds a l

/-- Structural recursion avoids compiler-generated map specializations. -/
def cubeClauses : Cube → Cnf
  | [] => []
  | l :: ls => [l] :: cubeClauses ls

def negateCube : Cube → Clause
  | [] => []
  | l :: ls => l.neg :: negateCube ls

/-- One disjunction of negated literals for each cube. Its UNSAT certifies
coverage of *all* assignments, independently of the base formula. -/
def negatedCubes : List Cube → Cnf
  | [] => []
  | cube :: cubes => negateCube cube :: negatedCubes cubes

private theorem cubeClauses_eq_map (cube : Cube) :
    cubeClauses cube = cube.map (fun l => [l]) := by
  induction cube with
  | nil => rfl
  | cons l ls ih => simp only [cubeClauses, List.map_cons, ih]

private theorem negateCube_eq_map (cube : Cube) : negateCube cube = cube.map Lit.neg := by
  induction cube with
  | nil => rfl
  | cons l ls ih => simp only [negateCube, List.map_cons, ih]

private theorem negatedCubes_eq_map (cubes : List Cube) :
    negatedCubes cubes = cubes.map negateCube := by
  induction cubes with
  | nil => rfl
  | cons cube cubes ih => simp only [negatedCubes, List.map_cons, ih]

theorem cubeClauses_holds (a : Assignment) (cube : Cube) :
    satisfies a (cubeClauses cube) ↔ Cube.Holds a cube := by
  rw [cubeClauses_eq_map]
  constructor
  · intro h l hl
    have hu := h [l] (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simpa only [Clause.Holds, List.mem_singleton, exists_eq_left] using hu
  · intro h clause hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, List.mem_singleton_self l, h l hl⟩

private theorem neg_holds_iff (a : Assignment) (l : Lit) :
    Lit.Holds a l.neg ↔ ¬ Lit.Holds a l := by
  simp only [Lit.Holds, Lit.neg]
  cases a l.1 <;> cases l.2 <;> decide

theorem negatedCube_holds (a : Assignment) (cube : Cube) :
    Clause.Holds a (negateCube cube) ↔ ¬ Cube.Holds a cube := by
  rw [negateCube_eq_map]
  constructor
  · rintro ⟨l, hl, ha⟩ hcube
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact (neg_holds_iff a k).mp ha (hcube k hk)
  · intro hn
    apply Classical.byContradiction
    intro hneg
    apply hn
    intro l hl
    apply Classical.byContradiction
    intro hfalse
    exact hneg ⟨l.neg, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (neg_holds_iff a l).mpr hfalse⟩

/-- Refuted negated cubes are exactly an assignment cover. -/
theorem negatedCubes_unsat_iff (cubes : List Cube) :
    (negatedCubes cubes).Unsat ↔ ∀ a, ∃ cube ∈ cubes, Cube.Holds a cube := by
  classical
  simp [Cnf.Unsat, satisfies, negatedCubes_eq_map, negatedCube_holds]

/-- Independent leaf refutations plus a refuted cover imply base UNSAT.
Empty, repeated, overlapping, and contradictory cubes need no special cases. -/
theorem cubeAndConquer_sound (base : Cnf) (cubes : List Cube)
    (leaves : ∀ cube ∈ cubes, (base ++ cubeClauses cube).Unsat)
    (cover : (negatedCubes cubes).Unsat) : base.Unsat := by
  intro a ha
  obtain ⟨cube, hc, hcube⟩ := (negatedCubes_unsat_iff cubes).mp cover a
  apply leaves cube hc a
  intro clause hclause
  rcases List.mem_append.mp hclause with hbase | hunit
  · exact ha clause hbase
  · exact (cubeClauses_holds a cube).mpr hcube clause hunit

/-- Certificate-level interface: neither solver nor cube generator is trusted. -/
theorem cubeAndConquer_checkRup (base : Cnf) (cubes : List Cube)
    (leafProof : Cube → RupProof) (coverProof : RupProof)
    (leaves : ∀ cube ∈ cubes, checkRup (base ++ cubeClauses cube) (leafProof cube) = true)
    (cover : checkRup (negatedCubes cubes) coverProof = true) : base.Unsat := by
  exact cubeAndConquer_sound base cubes
    (fun cube hc => checkRup_sound _ _ (leaves cube hc))
    (checkRup_sound _ _ cover)

end SchneewolfMath.Sat
