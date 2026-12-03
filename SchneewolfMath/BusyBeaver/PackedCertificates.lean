import SchneewolfMath.BusyBeaver.BB4Check

namespace SchneewolfMath.BusyBeaver

/-- Total base-two decoding. Malformed encodings are still checked by the
ordinary ghost checker; no property of the external encoder is assumed. -/
def unpackSymbols : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | count + 1, bits, data => data % 2^bits :: unpackSymbols count bits (data / 2^bits)

theorem unpackSymbols_length (count bits data : Nat) :
    (unpackSymbols count bits data).length = count := by
  induction count generalizing data with
  | zero => rfl
  | succ count ih => simp only [unpackSymbols, List.length_cons, ih]

def unpackLocal4 (width bits data : Nat) : GhostNGram.Local 4 :=
  ⟨⟨data % 4, Nat.mod_lt _ (by decide)⟩,
   data / 4 % 2^bits,
   unpackSymbols width bits (data / 2^(2 + 2*bits)),
   unpackSymbols width bits (data / 2^(2 + (2+width)*bits)),
   data / 2^(2+bits) % 2^bits⟩

/-- The height is structural fuel, so even adversarial packed trees terminate. -/
def unpackTree4 (width bits : Nat) : Nat → Nat → Nat → GhostNGram.LocalTree 4
  | 0, _, _ => .empty
  | height + 1, count, data =>
    if count = 0 then .empty else
    let size := 2 + (2 + 2*width)*bits
    let left := count / 2
    .node (unpackLocal4 width bits data)
      (unpackTree4 width bits height left (data / 2^size))
      (unpackTree4 width bits height (count-left-1) (data / 2^(size*(left+1))))

def unpackWindows : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _ => []
  | count + 1, width, bits, data => unpackSymbols width bits data ::
      unpackWindows count width bits (data / 2^(width*bits))

def unpackCertificate4 (width bits height count leftCount rightCount
    data leftData rightData : Nat) : GhostNGram.Certificate 4 :=
  ⟨unpackWindows leftCount width bits leftData,
   unpackWindows rightCount width bits rightData,
   unpackTree4 width bits height count data⟩

theorem unpackCertificate4_neverHalts (M : Machine 4)
    (width bits height count leftCount rightCount data leftData rightData : Nat)
    (h : GhostNGram.check M (unpackCertificate4 (width+1) bits height count leftCount
      rightCount data leftData rightData) width = true) : ∀ k, ¬ HaltsIn M k :=
  GhostNGram.check_neverHalts M _ width h

/-- Compact machine tables use the same twenty actions as the TNF enumeration. -/
def unpackAction4 (code : Nat) : Action 4 :=
  (decide (code / 10 % 2 = 1), if code / 5 % 2 = 1 then .R else .L,
    if code % 5 = 0 then none else some ⟨(code % 5 - 1) % 4, Nat.mod_lt _ (by decide)⟩)

def unpackMachine4 (code : Nat) : Machine 4 :=
  fun q b => unpackAction4 (code / 20^(2*q.val + if b then 1 else 0) % 20)

def unpackPartial4 (code : Nat) : PartialMachine 4 := fun q b =>
  let digit := code / 21^(2*q.val + if b then 1 else 0) % 21
  if digit = 0 then none else some (unpackAction4 (digit-1))

end SchneewolfMath.BusyBeaver
