import SchneewolfMath.BusyBeaver.SlimTNF

open SchneewolfMath.BusyBeaver

/- Native enumeration is a diagnostic, not a proof of a numerical theorem.
The executable definitions below are proved equal to the library definitions,
which deliberately suppress compiler-generated auxiliary axioms. -/

def liveActions (n introduced : Nat) (first : Bool) : List (Action n) :=
  [false, true].flatMap fun w =>
    (if first then [Dir.R] else [Dir.L, Dir.R]).flatMap fun d =>
      ((List.finRange n).filter (fun q => q.val ≤ introduced)).map (fun q => (w, d, some q))

theorem liveActions_eq (n introduced : Nat) (first : Bool) :
    liveActions n introduced first = slimLiveActions n introduced first := rfl

def introducedAfter {n : Nat} (introduced : Nat) (a : Action n) : Nat :=
  match a.2.2 with
  | none => introduced
  | some q => max introduced (q.val + 1)

def count {n : Nat} [NeZero n] (bound : Nat) : Nat → Nat → Bool → PartialMachine n → Nat
  | 0, _, _, P => if (firstQuery P bound initial).isNone then 1 else 0
  | fuel + 1, introduced, first, P =>
    match firstQuery P bound initial with
    | none => 1
    | some (q, b) => 1 + if fuel = 0 then 0 else
      ((liveActions n introduced first).map (fun a =>
        count bound fuel (introducedAfter introduced a) false (defineAction P q b a))).sum

theorem count_eq {n : Nat} [NeZero n] (bound fuel introduced : Nat) (first : Bool)
    (P : PartialMachine n) : count bound fuel introduced first P =
      slimLeafCount bound fuel introduced first P := by
  induction fuel generalizing introduced first P with
  | zero => rfl
  | succ fuel ih =>
    simp only [count, slimLeafCount, liveActions_eq, ih]
    rfl

#check @liveActions_eq
#print axioms liveActions_eq
#check @count_eq
#print axioms count_eq

def main : IO Unit := do
  for (n, budget, expected) in [(2, 6, 61), (3, 21, 5417), (4, 107, 858909)] do
    if h : n ≠ 0 then
      let _ : NeZero n := ⟨h⟩
      let leaves := count budget (2 * n) 1 true (emptyPartial : PartialMachine n)
      IO.println s!"BB{n}, budget={budget}: {leaves} leaves"
      (← IO.getStdout).flush
      if leaves != expected then throw (IO.userError s!"BB{n} leaf count mismatch")
