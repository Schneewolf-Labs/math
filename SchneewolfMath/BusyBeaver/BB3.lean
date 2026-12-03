import SchneewolfMath.BusyBeaver.BB3.First02
import SchneewolfMath.BusyBeaver.BB3.First03
import SchneewolfMath.BusyBeaver.BB3.First06
import SchneewolfMath.BusyBeaver.BB3.First07
import SchneewolfMath.BusyBeaver.BB3.First10
import SchneewolfMath.BusyBeaver.BB3.First11
import SchneewolfMath.BusyBeaver.BB3.First14
import SchneewolfMath.BusyBeaver.BB3.First15

namespace SchneewolfMath.BusyBeaver

theorem first00_checked : checkFirst3 (false, .L, none) = true := by decide +kernel
theorem first01_checked : checkFirst3 (false, .L, some 0) = true := by decide +kernel
theorem first04_checked : checkFirst3 (false, .R, none) = true := by decide +kernel
theorem first05_checked : checkFirst3 (false, .R, some 0) = true := by decide +kernel
theorem first08_checked : checkFirst3 (true, .L, none) = true := by decide +kernel
theorem first09_checked : checkFirst3 (true, .L, some 0) = true := by decide +kernel
theorem first12_checked : checkFirst3 (true, .R, none) = true := by decide +kernel
theorem first13_checked : checkFirst3 (true, .R, some 0) = true := by decide +kernel

/-- `a && b = true` from both conjuncts (core's `Bool.and_eq_true` is an Eq of Props here). -/
theorem and_true_of {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha; subst hb; rfl

-- Each branch is independently reduced by Lean's kernel. The exhaustive
-- tree and every supplied certificate remain inside the trusted check.
theorem all3_checked : checkAll3 = true := by
  change every checkFirst3 actions3 = true
  exact and_true_of first00_checked (and_true_of first01_checked (and_true_of first02_checked (and_true_of first03_checked (and_true_of first04_checked (and_true_of first05_checked (and_true_of first06_checked (and_true_of first07_checked (and_true_of first08_checked (and_true_of first09_checked (and_true_of first10_checked (and_true_of first11_checked (and_true_of first12_checked (and_true_of first13_checked (and_true_of first14_checked (and_true_of first15_checked (rfl))))))))))))))))

theorem bb3 : BB 3 21 :=
  ⟨⟨champion3, champion3_halts⟩, checkAll3_sound all3_checked⟩

end SchneewolfMath.BusyBeaver
