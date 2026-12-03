import SchneewolfMath.BusyBeaver.Enumeration
import SchneewolfMath.BusyBeaver.Champions

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace SchneewolfMath.BusyBeaver

-- Each first-action check has a separate kernel reduction cache.
private noncomputable def checkFirst2 (a : Action 2) : Bool :=
  every (fun b => every (fun c => every (fun d =>
    checkBound (table2 a b c d) 6) actions2) actions2) actions2

private theorem bb2_first00_checked : checkFirst2 (false, .L, none) = true := by decide +kernel
private theorem bb2_first01_checked : checkFirst2 (false, .L, some 0) = true := by decide +kernel
private theorem bb2_first02_checked : checkFirst2 (false, .L, some 1) = true := by decide +kernel
private theorem bb2_first03_checked : checkFirst2 (false, .R, none) = true := by decide +kernel
private theorem bb2_first04_checked : checkFirst2 (false, .R, some 0) = true := by decide +kernel
private theorem bb2_first05_checked : checkFirst2 (false, .R, some 1) = true := by decide +kernel
private theorem bb2_first06_checked : checkFirst2 (true, .L, none) = true := by decide +kernel
private theorem bb2_first07_checked : checkFirst2 (true, .L, some 0) = true := by decide +kernel
private theorem bb2_first08_checked : checkFirst2 (true, .L, some 1) = true := by decide +kernel
private theorem bb2_first09_checked : checkFirst2 (true, .R, none) = true := by decide +kernel
private theorem bb2_first10_checked : checkFirst2 (true, .R, some 0) = true := by decide +kernel
private theorem bb2_first11_checked : checkFirst2 (true, .R, some 1) = true := by decide +kernel

private theorem and_true2_of {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  subst ha; subst hb; rfl

theorem all2_checked : checkAll2 = true := by
  change every checkFirst2 actions2 = true
  exact and_true2_of bb2_first00_checked (and_true2_of bb2_first01_checked (and_true2_of bb2_first02_checked (and_true2_of bb2_first03_checked (and_true2_of bb2_first04_checked (and_true2_of bb2_first05_checked (and_true2_of bb2_first06_checked (and_true2_of bb2_first07_checked (and_true2_of bb2_first08_checked (and_true2_of bb2_first09_checked (and_true2_of bb2_first10_checked (and_true2_of bb2_first11_checked (rfl))))))))))))

theorem bb2 : (∃ M : Machine 2, HaltsIn M 6) ∧
    ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6 :=
  ⟨⟨champion2, champion2_halts⟩, checkAll2_sound all2_checked⟩

end SchneewolfMath.BusyBeaver
