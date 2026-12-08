import SchneewolfMath.Graceful.Checker

namespace SchneewolfMath.Graceful

private def path3 : ParentArray 3 := .snoc (.snoc .root 0) 1
private def star4 : ParentArray 4 := .snoc (.snoc (.snoc .root 0) 0) 0
private def labels {n : Nat} (xs : List Nat) : Fin n → Nat := fun i => xs.getD i.val 0

-- Valid witnesses, including the empty and singleton conventions.
example : checkGraceful .empty (labels []) = true := by decide +kernel
example : checkGraceful .root (labels [0]) = true := by decide +kernel
example : checkGraceful path3 (labels [0, 2, 1]) = true := by decide +kernel
example : checkGraceful star4 (labels [0, 1, 2, 3]) = true := by decide +kernel

-- Repeated edge differences, repeated vertex labels, and out-of-range labels.
example : checkGraceful path3 (labels [0, 1, 2]) = false := by decide +kernel
example : checkGraceful path3 (labels [0, 2, 0]) = false := by decide +kernel
example : checkGraceful path3 (labels [0, 3, 1]) = false := by decide +kernel

-- Coverage cannot be replaced by an empty, truncated, or padded table.
example : checkCertificates (allParentArrays 2) [] = false := by decide +kernel
example : checkCertificates (allParentArrays 2) [([0], [0])] = false := by decide +kernel
example : checkCertificates (allParentArrays 2) [([1], [0, 1])] = false := by decide +kernel
example : checkCertificates (allParentArrays 2) [([0], [0, 1, 2])] = false := by decide +kernel
example : checkCertificates (allParentArrays 2) [([0], [0, 1]), ([0], [0, 1])] = false := by
  decide +kernel

end SchneewolfMath.Graceful
