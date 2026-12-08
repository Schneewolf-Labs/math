import SchneewolfMath.APN.Defs
import Std

namespace SchneewolfMath.APN

/-- Bounded structural list traversals check the range and injectivity. -/
def checkPermOn (n : Nat) (tbl : List Nat) : Bool :=
  let xs := List.range (2 ^ n)
  xs.all (fun x => decide (tbl.getD x 0 < 2 ^ n)) &&
  xs.all (fun x => xs.all (fun y =>
    decide (tbl.getD x 0 = tbl.getD y 0 → x = y)))

theorem checkPermOn_sound (n : Nat) (tbl : List Nat)
    (h : checkPermOn n tbl = true) : IsPermOn n (fun x => tbl.getD x 0) := by
  simp only [checkPermOn, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, fun x y hx hy => h.2 x hx y hy⟩

/-- Cache the derivative values before comparing pairs of inputs. All iteration
is structural recursion over explicit finite lists. -/
noncomputable def checkDerivative (n : Nat) (tbl : List Nat) (a : Nat) : Bool :=
  let row := (List.range (2 ^ n)).map fun x =>
    (x, tbl.getD (x ^^^ a) 0 ^^^ tbl.getD x 0)
  row.all fun p => row.all fun q =>
    decide (p.2 = q.2 → q.1 = p.1 ∨ q.1 = p.1 ^^^ a)

noncomputable def checkAPN (n : Nat) (tbl : List Nat) : Bool :=
  (List.range (2 ^ n)).all fun a => a == 0 || checkDerivative n tbl a

theorem checkDerivative_sound (n : Nat) (tbl : List Nat) (a : Nat)
    (h : checkDerivative n tbl a = true) :
    ∀ x y, x < 2 ^ n → y < 2 ^ n →
      tbl.getD (x ^^^ a) 0 ^^^ tbl.getD x 0 =
        tbl.getD (y ^^^ a) 0 ^^^ tbl.getD y 0 → y = x ∨ y = x ^^^ a := by
  simp only [checkDerivative, List.all_eq_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq]
    at h
  exact fun x y hx hy => h x hx y hy

theorem checkAPN_sound (n : Nat) (tbl : List Nat)
    (h : checkAPN n tbl = true) : IsAPN n (fun x => tbl.getD x 0) := by
  intro a x y ha han hx hy hd
  have hrow := (List.all_eq_true.mp h) a (List.mem_range.mpr han)
  have ha0 : (a == 0) = false := by simp; omega
  simp only [ha0, Bool.false_or] at hrow
  exact checkDerivative_sound n tbl a hrow x y hx hy hd

end SchneewolfMath.APN
