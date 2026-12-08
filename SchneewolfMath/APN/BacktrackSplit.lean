import SchneewolfMath.APN.Backtrack

namespace SchneewolfMath.APN.Backtrack

def initialPrefix : List Nat := [0, 1, 2, 4, 8]

/-- The occupied cells of the five forced assignments. The root equality below
checks this literal by kernel reduction from the empty state. -/
def initialMask : Nat := 21267729062816043315158537314649636864

noncomputable def firstBranch (v : Nat) : Bool :=
  if permitted initialPrefix initialMask v then
    search 10 (initialPrefix ++ [v]) (insertKeys (newKeys initialPrefix v) initialMask)
  else true

noncomputable def secondBranch (v w : Nat) : Bool :=
  if permitted initialPrefix initialMask v then
    let p := initialPrefix ++ [v]
    let mask := insertKeys (newKeys initialPrefix v) initialMask
    if permitted p mask w then
      search 9 (p ++ [w]) (insertKeys (newKeys p w) mask)
    else true
  else true

private theorem forced_step (fuel : Nat) (p : List Nat) (mask v : Nat)
    (hc : candidates p.length = [v]) (hv : permitted p mask v = true) :
    search (fuel + 1) p mask =
      search fuel (p ++ [v]) (insertKeys (newKeys p v) mask) := by
  rw [search, hc]
  simp only [List.all_cons, List.all_nil, hv, ↓reduceIte, Bool.and_true]

theorem root_prefix : search 16 [] 0 = search 11 initialPrefix initialMask := by
  calc
    search 16 [] 0 = search 15 [0] 0 :=
      forced_step 15 [] 0 0 (by decide) (by decide)
    _ = search 14 [0, 1] 131072 :=
      forced_step 14 [0] 0 1 (by decide) (by decide)
    _ = search 13 [0, 1, 2] 2251816993685504 :=
      forced_step 13 [0, 1] 131072 2 (by decide) (by decide)
    _ = search 12 [0, 1, 2, 4] 6755554064203776 :=
      forced_step 12 [0, 1, 2] 2251816993685504 4 (by decide) (by decide)
    _ = search 11 initialPrefix initialMask :=
      forced_step 11 [0, 1, 2, 4] 6755554064203776 8 (by decide) (by decide)

theorem root_split : search 16 [] 0 = (List.range 16).all firstBranch := by
  rw [root_prefix, search]
  rfl

theorem first_split (v : Nat) :
    firstBranch v = (List.range 16).all (secondBranch v) := by
  unfold firstBranch secondBranch
  split <;> rename_i h
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

end SchneewolfMath.APN.Backtrack
