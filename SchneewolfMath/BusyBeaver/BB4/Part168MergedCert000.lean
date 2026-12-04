import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c0M : Machine 4 := unpackMachine4 391053397
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000f300200334c0cd0c03b000c300c73030000c030300003000f1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 2) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 391053537
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1cff303103c70fc00f303c03f03fc
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700dcfc4ff1ffc40cd
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f338fceff38c0e3f37fcd3008cce
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 391053597
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c4033cc0cf000f1000f03330cccc33030000c0303000cc3003c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cccc30030f330e3000cc0c3cc03b30020c0380ccd00334c0cd33334330e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 11911077217
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc003c0003cc008300e3000c00f1003373030000c03030300c4c0cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 24711077217
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c43330cccc33030000c0303000cc000f1
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f000fc0cc33330f003f0030f330e3000f300ecc008300e0cc38c0c3
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 391093217
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000f300e0cc3b330e33337300200334c0cd03334300e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1671101217
noncomputable def c6tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40f000c70310cc0f3000c0c30f0c3f30
noncomputable def c6tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f1ccc4f31fcc43f1
noncomputable def c6tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c6tll c6tlr
noncomputable def c6trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c6trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00f3c38cce330bcc2303b003
noncomputable def c6tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c6trl c6trr
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tll_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tll.values = true := by
  decide +kernel
theorem c6tlr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tlr.values = true := by
  decide +kernel
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c6tll c6tlr (by decide +kernel) c6tll_closed c6tlr_closed
theorem c6trl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trl.values = true := by
  decide +kernel
theorem c6trr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6trr.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c6trl c6trr (by decide +kernel) c6trl_closed c6trr_closed
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14471101217
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c733313ccc7f331300c40331000c03030cc0c03331
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc300e3000cc03f0c308f0c230337c0cdcc00bf0c2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 2) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 2) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 391109217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c43330cccc33030000c0303000cc000f1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc33330c00c3ccc38c0033030c300ecc0383302cc0080302ccc08330e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 391117237
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15865ae40d556196b90154045605405500002810000000ca055350000da1001c8ac33600d5561674c53555859d30aa28008a980000000060000056167149ab60022a61aa722b0cd8
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a2b0b2b6aa68ac2cad4530000403001a8ac1599aa6a2b056656cc000100e6ad8000302000a0001439535011586d035404567054d501159c12a8a0000c09aa98008556
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431656568505) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22a8ac00040000), (unpackWindows 11 3 5 0x1356daa9b54d001aa9a94d501aa015455140028000), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431656568505) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 391117277
noncomputable def c10tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53555859d91595561676453555859cd1595561673403555859d932ac8008a9800015859cd0aa28008a980000000060000056167146ab20022a600d55616734
noncomputable def c10tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x159556556b90354045732400056556b903555955ae54d556556b90000000ca0405501158156a9c8acaba32a722b2ae801540000a055950000ca1
noncomputable def c10tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1915431656) c10tll c10tlr
noncomputable def c10trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32a6a2b2556001c8ac3569aac8008556001a8ac9559aa6a2b25562a8a0000c0b2ac8000302035404561954d5011586556540456194002800050e
noncomputable def c10trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed011594353b4045650f2a6a2b0b2b6ab28ac2caf2aca2b0b2b000a8ac2cac006a2b0b2bca9c8ac35694530000403564c000100daa6a2b0b2b
noncomputable def c10tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831571492186) c10trl c10trr
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431567424713) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11545648ac00040000), (unpackWindows 15 3 5 0x19565aace54e6a9c003b2a6b54d001aaca94d501aa015455140028000), c10t⟩
theorem c10tll_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tll.values = true := by
  decide +kernel
theorem c10tlr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tlr.values = true := by
  decide +kernel
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1915431656) c10tll c10tlr (by decide +kernel) c10tll_closed c10tlr_closed
theorem c10trl_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trl.values = true := by
  decide +kernel
theorem c10trr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10trr.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 2) c10tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831571492186) c10trl c10trr (by decide +kernel) c10trl_closed c10trr_closed
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431567424713) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 391117337
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550115815015559560d405500002810000000ca0400059c32812a8a0022a60aa6a2b2ae00000000060000042ce18000015859c50aa6cab2ae0
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5371595650c002a2b0b2b000b2ac2cad4dc01159432a9a8ac3168aa6cab0c5a2a8a0000c08002800050e000b0b394394530000403
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907283129) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0b5655022b2ac91594ab045610b380040000), (unpackWindows 5 3 5 0x154d015455140028000), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907283129) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 391117377
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x155585b2c405556558650000000ca04000599528101540456054aaca2b2ae82ab32acaba0aa28008a9800000000600000561671400010b32a600550000281
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x159d01159435675595650c002a2b0b2b000b2ac2cac003561663b2ab28ac3568aaccab0d5a00010b38c08002800050e000b0b315594530000403
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0b5655022b2ac91594ab045610b300040000), (unpackWindows 5 3 5 0x1559015455140028000), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 2) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 2) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 391117397
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1550a3ae8400000032810000e40ca0405501138152a8a0022660aabce189b00000000060000051c818000013851c500550000281
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55d989c314c002a270a2b000b89c28ad5762270c532aaf38518e945300004032a8a0000c08002800050e000b4721438000428e403
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22887348317) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270c4e148626044f1382270851d47200040000), (unpackWindows 5 3 5 0x1557015455140028000), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22887348317) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 391117497
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e89c2d4c006a270b5b514c000100caa28000302000a0001438002a270a2b0000000ca040004e166bc01540000a04aa28008998000000006000004e1479400013859ad00550113815
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x22689c00040000), (unpackWindows 4 3 5 0x15455140028000), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 391117537
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x154044e05405500002810000000ca0400051e328100014651e500004e1479400000000600000328f18000010a3c600aa28008998
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a270a2b514c000100c002b28ca2b000b0a328ac002b28f50e015538518f4aa28000302000a0001438002c28f50e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22902556221) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270a5194022689c2147b28f8518ca300040000), (unpackWindows 4 3 5 0x15455140028000), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22902556221) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 391133537
noncomputable def c16tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff030f3c3c0fc33f000c0c30f0c0ff0
noncomputable def c16tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c16tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c16tll c16tlr
noncomputable def c16trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c16trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f338fceff38c0e3ff7ffd3008cce
noncomputable def c16tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c16trl c16trr
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tll_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tll.values = true := by
  decide +kernel
theorem c16tlr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tlr.values = true := by
  decide +kernel
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c16tll c16tlr (by decide +kernel) c16tll_closed c16tlr_closed
theorem c16trl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trl.values = true := by
  decide +kernel
theorem c16trr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16trr.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c16trl c16trr (by decide +kernel) c16trl_closed c16trr_closed
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 391173217
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c40ff00ffc33ff000fc033f0000c03030cc0c333f0
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c300e0cf383fce03ff4cffd003f4c0fd30ff73002
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 391181217
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f40fd3fc43f1cfc7ff133c40f1c3c7c3000c0c30c0c7cf1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3b003f33bc0e3338fce3008ffdfff43fd33f7cfdcff4c0e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 391197237
noncomputable def c19tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc300f000fc00f30000c03030cc0c000f0
noncomputable def c19tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc40cf100fc4c03130c300f0c33c3000f1
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c19tll c19tlr
noncomputable def c19trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338300e0fc38c0fd33fc4c03d003f73002
noncomputable def c19trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c03c30cf0c30c30cf3b33ce3000f30c3
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c19t⟩
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  decide +kernel
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 391197257
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d58d9d900e72176764739c85d9d9332c8008a980000000060000056367142b0a0022a600072176764
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x739c042f365d9900085d5039c042f3640560115895739d58d9d9005600002810000000ca05d990000ca1
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62098990948) c20tll c20tlr
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x73b28ac6d2dcec810bb4b03b28ac6d2c002a2b1b33614c000100e593000040303b2042ed2c0ec8115946000a0001839cec800892e2b0a0000c080e722b1cd9739c8ac7365d9901158e5ccb20000c09cec8115946
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1915428057) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1154562042c0040000), (unpackWindows 11 3 5 0x19965cec81d97664e7380e7000e015856140028000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62098990948) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1915428057) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 391197297
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x565e7a8742e5885ea1d3396217a874ce5979f9f000565e7e7c02e5979f9f00056217a874ce5885f9f00056217e7c02e5885f9f00ac28008b98000000006000005e7a814ed3a0022e600005e7e7c0
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19da00085dd2e733f3f2c739ccfcfcb1000b3f3f2c4b9cafcfcb1ce72bf3f2c405ccfcfcb1000abf3f2c4056011799567680003a840000003281ce5979ea1d0056000028100013f3ca0405cafcfcb1
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796278630516) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb9cde7e63e000b79f98f805cde7e63e2e7285f98fb2ce8008a2e017285f98fb39ca17e63eed3a0000c0b39622f3ef92b0a0000c0805622f3ef92e58042fbe7396010bef92e588bcfbe4002800060e
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b208bcfdaf2c822f3f6bcb20042fdaf2cea2f3d532b20042fdac00822f3f6bcb3a042f54c002a2f3d332b3a042f54d85300004032b3a045e93b2ce8117a4ea74c000100cacea2f3d53
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546802546238) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776506993141) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179f90bf011745e6042c0040000), (unpackWindows 13 3 5 0x769dcb3a567739c97390172ced3396172c015856140028000), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796278630516) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546802546238) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776506993141) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 391197397
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1551a3ae8400000032810000e40ca0405501138952a8a0022660aabce389b00000000060000051c8180000138d1c500550000281
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55d989c714c002a271a2b000b89c68ad5762271c532aaf38d18e945300004032a8a0000c08002800050e000b4721438000468e403
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22891542749) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x271c4e348e26044f138a2718d1d47200040000), (unpackWindows 5 3 5 0x1557015455140028000), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22891542749) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 391197437
noncomputable def c23tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff003cc030f0000c03030cc0c330f0
noncomputable def c23tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d033c4c3f133fc4c03130cf00f3c33cf000f1
noncomputable def c23tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c23tll c23tlr
noncomputable def c23trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38300e0fc3b30ce03ff4cffd303f403fd30ff73002
noncomputable def c23trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0c0fc30ff0c03c33000c30c3cc30c33c3
noncomputable def c23tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c23trl c23trr
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c23t⟩
theorem c23tll_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tll.values = true := by
  decide +kernel
theorem c23tlr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tlr.values = true := by
  decide +kernel
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c23tll c23tlr (by decide +kernel) c23tll_closed c23tlr_closed
theorem c23trl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trl.values = true := by
  decide +kernel
theorem c23trr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23trr.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c23trl c23trr (by decide +kernel) c23trl_closed c23trr_closed
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 391197457
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c33cf0f33c0ccf3333cfccf0033c30cf33030000c0303003cc3c33c
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf130fc4f0f10c3c730f1fc3c4c031f00c4ff3c0fcf33f3cffcf000f1
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c24tll c24tlr
noncomputable def c24trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00e0fc38300ef03f730023c03bc03d003f7f3f1ccfc4f3f1300f4c0fd
noncomputable def c24trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0ff3c300f0c33c3ccf0f30c33c30cc0033c33bf0ce0c30ff0c3
noncomputable def c24tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c24trl c24trr
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24trl_closed : every (GhostNGram.checkLocal c24M c24S 2) c24trl.values = true := by
  decide +kernel
theorem c24trr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24trr.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 2) c24tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c24trl c24trr (by decide +kernel) c24trl_closed c24trr_closed
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 2) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 391197497
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c3f133cf0c031003c4033c30cf33030000c0303003cc00f3c
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30c30f30c300f0c3f0ecc33b3002003f4c0fd0c038c003
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 2) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 2) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 391197537
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40f3c00cf0c33c33cf00cf00f3c33030000c0303003cc33cf0
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f403fd33cf400fd303f4cff1300f403f1033c4ccf130fc4c33d
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33b3ccecfc3830cecc338330eccc38300e33ff73002cc0383f0e
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0c3cc3cf30c30c3cff38c003cc30c03c3
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 391197557
noncomputable def c27tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1580000a040000003281015d79ea3d0b975e7a8f4ce5d79ea3d0057217a8f42e5c85ea3d0ac28008b98000000006000005e7a894ed3a0022e63397217a8f4
noncomputable def c27tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x77680021774b97010bee901733d472e4b9ccf51cb9ce733d472e4b9caf51cb9ce72bd472e4002af51cb90158045e655dda0000ea10172bd472e4002cf51cb9
noncomputable def c27tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83169921) c27tll c27tlr
noncomputable def c27trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce7285e9d18002de7a746cbba00228b805ca17a7462e7285e9d18ac28000302ed3a0000c0b39722f3ee9015c8bcfba4b9722f3ee97768045e7d4002800060e
noncomputable def c27trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaeea2f3d53cbba8bcf54c002a2f3d332bba042f54f2ee810bd53cbba045e93985300004032e7379e9d1b39cde7a7462bba045e93a9d30000403
noncomputable def c27tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24929347398) c27trl c27trr
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545228164841) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179e90bd011745e6042c0040000), (unpackWindows 14 3 5 0x3b4ee5dd2bbb9ce4b9c80b977699cb8b9700ae015856140028000), c27t⟩
theorem c27tll_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tll.values = true := by
  decide +kernel
theorem c27tlr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tlr.values = true := by
  decide +kernel
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83169921) c27tll c27tlr (by decide +kernel) c27tll_closed c27tlr_closed
theorem c27trl_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trl.values = true := by
  decide +kernel
theorem c27trr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27trr.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 2) c27tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24929347398) c27trl c27trr (by decide +kernel) c27trl_closed c27trr_closed
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 2) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545228164841) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 391197597
noncomputable def c28tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c00cf0c33c03cf00330000c03030cc0c00f30
noncomputable def c28tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd300f4c33d33cf4ccf1003c4c0f1033c4c3f1
noncomputable def c28tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c28tll c28tlr
noncomputable def c28trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cce0fc3b3f0ecc338330ecc008300ecc03b330e
noncomputable def c28trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c03c30cf0c3cc30c30f30c30330f3cc3
noncomputable def c28tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c28trl c28trr
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c28t⟩
theorem c28tll_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tll.values = true := by
  decide +kernel
theorem c28tlr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tlr.values = true := by
  decide +kernel
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c28tll c28tlr (by decide +kernel) c28tll_closed c28tlr_closed
theorem c28trl_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trl.values = true := by
  decide +kernel
theorem c28trr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28trr.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 2) c28tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c28trl c28trr (by decide +kernel) c28trl_closed c28trr_closed
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 2) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 8263061217
noncomputable def c29tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30031300c4f030fc0c00031f00c03030000c30030300c33030
noncomputable def c29tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0034f0f1fc3c4000df03c430f1003c700f1303c730f1
noncomputable def c29tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c29tll c29tlr
noncomputable def c29trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002cc00b30cd3c337f0cd30337c0cdf003400cdc033430cd
noncomputable def c29trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c000fc003cc00f3000c3003cc038f00efc03b3003
noncomputable def c29tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c29trl c29trr
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c29t⟩
theorem c29tll_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tll.values = true := by
  decide +kernel
theorem c29tlr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tlr.values = true := by
  decide +kernel
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c29tll c29tlr (by decide +kernel) c29tll_closed c29tlr_closed
theorem c29trl_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trl.values = true := by
  decide +kernel
theorem c29trr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29trr.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 2) c29tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c29trl c29trr (by decide +kernel) c29trl_closed c29trr_closed
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 2) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 8263069217
noncomputable def c30tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30031300c4f030fc0c00031f00c03030000c30030300c33030
noncomputable def c30tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0334f0f1fc3c400cdf03c430f1003c700f1303c730f1
noncomputable def c30tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c30tll c30tlr
noncomputable def c30trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ef003b30020003b000e3c337f0cdf033430cdcc3343002
noncomputable def c30trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c000fc003cc00f3000c3003cc038f00efc03b3003
noncomputable def c30tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c30trl c30trr
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c30t⟩
theorem c30tll_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tll.values = true := by
  decide +kernel
theorem c30tlr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tlr.values = true := by
  decide +kernel
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c30tll c30tlr (by decide +kernel) c30tll_closed c30tlr_closed
theorem c30trl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trl.values = true := by
  decide +kernel
theorem c30trr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30trr.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c30trl c30trr (by decide +kernel) c30trl_closed c30trr_closed
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 8263077217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30337f0f10033730f1003c430f13c3c4c0313c0c3f0300c0c00030300c3c030cc0c3c031
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fc003cc00fcc00cc0030c00c000f3c03b30020c038f0cd0c33730cdfc337f00e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 2) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 8263093217
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c400cd003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f3000c3003cc00f300e0cc3b300203334cccd0c03b330e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 2) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 8263101217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10655c540005a197150000cab8a04000432e2810000c655c54002da0cac801540000a04002b18cac800000000600002a2d0ca8000b0632b200000003281
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595a0c65701648b4199caa28008b1b0164c63195c059418c657000b68664e94530000403000a0001438002b19593a000b06564e80550116817
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d0c8116832ac6551685a0c8318c6300040000), (unpackWindows 4 3 5 0x15455140028000), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 2) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 2) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 8263109217
noncomputable def c34tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334c331003c4c031000c03030cc0c0cc31
noncomputable def c34tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03b30c20c0383302cc00b3c0200c0b3302
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c34tll c34tlr
noncomputable def c34trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c3c03cf00c0c033000c3003cc00ccc03
noncomputable def c34trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303cc00f0303cc0c30cc0f33030030c000f
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c34t⟩
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  decide +kernel
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 8263117217
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc300e0f03b3302cc00b3c02cc30800cd30cc400f1300c400300c0c33030330c4c0cd
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0f3003c0c0f3030c3303ccc0c000f00c0c3c03cf00c0c030c00f30033300cc303
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 2) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 2) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 8263149217
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00fcc00c000f3000c300ecc0383003303f400f1003f73030000c03030300c73002
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 8263173217
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1003f4c0310ffc33ff0003c433f0ccfc33030000c0303000fc00ff0
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f3000c3003cc00c300e0cf38cffd30ff40ffdcc0083fce
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 8263181217
noncomputable def c38tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc433f1ccfc7f0f1cc3c4f0f100fc400f1300c7c0313c0c000300c0c33030fc0c030f1
noncomputable def c38tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd3c3f7f0fd0c3f4c0fdf03f730fdf00f7fff1300f73ff103fc43ff13ffc400fd
noncomputable def c38tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c38tll c38tlr
noncomputable def c38trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00ecc008300e3fff43ffdcfff7fffd33ff7f3fd03ff733fdf0ff433fd3cff7cffd
noncomputable def c38trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f0003cc00f0c00fffce3000f30030ff38f3cefcf3bf0ce0c338f0ce0cf38ffce
noncomputable def c38tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c38trl c38trr
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c38t⟩
theorem c38tll_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tll.values = true := by
  decide +kernel
theorem c38tlr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tlr.values = true := by
  decide +kernel
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c38tll c38tlr (by decide +kernel) c38tll_closed c38tlr_closed
theorem c38trl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trl.values = true := by
  decide +kernel
theorem c38trr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38trr.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c38trl c38trr (by decide +kernel) c38trl_closed c38trr_closed
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 8263189217
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0080cfd333f400fd033c4ccf1303f400f1cccc0c03100cc000300c0c330300ccc0c0f1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3003f30030003c00cf3000c330eccc38300e0cf0b33c2cc0383003
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 8263197217
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c400fd30cc4c031330c4cf310ccc03c30cf0c33030000c03030030c33330
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33000c300ecf30b33c20f03b3302cfc0b3002033f4ccfdcf00b30c2
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f033030ccf03ccc0c0f030fc0f3c0330c0ccc03cc00c0c030f00c3303
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf3333c0f0f3303cc30f33c3c000f3003c33c300f0cc3c3ccf0c0c0f
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 9543093217
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031cccc00031300c40330000c03030cc0c03330
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334c00d00334ccf1003c4c0f1033c4000d
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc38f002333343002cc008300e
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03cc00f0c03cf003f000c3003cc00c000f
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 2) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 2) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 9543173217
noncomputable def c42tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c000f00c3c033f0
noncomputable def c42tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd03fc4003d300f400f1300c43031cc0c403f1
noncomputable def c42tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c42tll c42tlr
noncomputable def c42trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ce3c008300e0c338300230ff40ffd33ff73002
noncomputable def c42trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f0003cc00f0c03f30033000fc0030c00cf003
noncomputable def c42tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c42trl c42trr
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c42t⟩
theorem c42tll_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tll.values = true := by
  decide +kernel
theorem c42tlr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tlr.values = true := by
  decide +kernel
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c42tll c42tlr (by decide +kernel) c42tll_closed c42tlr_closed
theorem c42trl_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trl.values = true := by
  decide +kernel
theorem c42trr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42trr.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 2) c42tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c42trl c42trr (by decide +kernel) c42trl_closed c42trr_closed
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 2) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 14663093217
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c400cd003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f3000c3003cc00f300e0cc3b300203334cccd0c03b330e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 2) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 2) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 14663101217
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x334c0cd3ccc7f331003c403310ccc73030000c03030300c73331
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fc3003cc00c003ffc308300ecc00830c23c308c003
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 14663109217
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001438002a2b692a00015756cd4aa280003020000ead8c0805500002810000000ca04006a2aeac000000000600aa68008ac0001aeabab000550115b35
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59011575b000d5755d6caa2800881b0000eaba06c002a2ae84b0001574100c05501106970000842100c00041084030000e82100c00055d0697
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1396669678595) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aea8115aba0eab91573a08821084200040000), (unpackWindows 4 3 5 0x15455140028000), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1396669678595) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 14663173217
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1003f4c0310ffc33ff0003c433f0ccfc33030000c0303000fc00ff0
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f3000c3003cc00c300e0cf38cffd30ff40ffdcc0083fce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 14663181217
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c0c30f0c00f1
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f703dcfc4ff1ffc40fd
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bc0e3338c02cff4ffdfff4c0e
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03ff3b003300c03f
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 14663197217
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa280003020000000ca040550113ab500013acead4006d6759c000000000600aa680089b8001a89d67000550000281
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a27582b01540439a5c0004eb06972a8a0021c6c0004ea8403514c000100c00021084030001542100c0005675403
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x567544eb3acc089cea8aa1084200040000), (unpackWindows 4 3 5 0x15455140028000), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c49M : Machine 4 := unpackMachine4 21063061217
noncomputable def c49tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c400313c3c3f0f0c00c7c0f00c3c300f0000c000f0303c330f0
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30037c00dfcfc4000dc003433f1ccfc4c3f100fc703f1f0fc4f3f1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c49tll c49tlr
noncomputable def c49trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3430020cf3733cd3cf3703cd30f37c0cdc0334c0cd00f37c3cd
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03fcc00c003fc00fff0ce3000f30ce0c03830ce3c3383003
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c49t⟩
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  decide +kernel
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  decide +kernel
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 21063069217
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6224f556514c000100caa28000302000a00014398ae0008c4a0000000ca0400049f561500000000600002a24faa801540000a040c50112e3d
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3140d4a1cc0066a50b2b0001285a0cd8ae001a96301540449e5caa2800891b0001042100c0005a0840300010b4100d5cc0000d23
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34636803) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x3528581a9011285a1a941127da08821084200040000), (unpackWindows 7 3 5 0xc570006018a015455140028000), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34636803) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 21063093217
noncomputable def c51tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c51tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c43ff0cffc0c031cf3c033f00c3c330f00f3c333f0
noncomputable def c51tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 240) c51tlll c51tllr
noncomputable def c51tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c34c3f133fc4c00d033c4ccf133cc400f1303c403f1
noncomputable def c51tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0080fcd33f3730023333403cd00334c0cd03334c3cd
noncomputable def c51tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c51tlrl c51tlrr
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c51tll c51tlr
noncomputable def c51trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b300e0f03b3c0eccf0b3fc2cfc0b30c2cf308300e
noncomputable def c51trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00f3fce3000c30030f33b3ccecfc3830cecc33b33ce
noncomputable def c51trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c51trll c51trlr
noncomputable def c51trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc330f0c3f03cfc0cc0c30cc0f33030f00f3c0330c0ccf03
noncomputable def c51trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff333fcc3ff330fcc33f000fcc03f030fccf3f
noncomputable def c51trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c51trrl c51trrr
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c51t⟩
theorem c51tlll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlll.values = true := by
  decide +kernel
theorem c51tllr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tllr.values = true := by
  decide +kernel
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 240) c51tlll c51tllr (by decide +kernel) c51tlll_closed c51tllr_closed
theorem c51tlrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrl.values = true := by
  decide +kernel
theorem c51tlrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlrr.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c51tlrl c51tlrr (by decide +kernel) c51tlrl_closed c51tlrr_closed
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trll_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trll.values = true := by
  decide +kernel
theorem c51trlr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trlr.values = true := by
  decide +kernel
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c51trll c51trlr (by decide +kernel) c51trll_closed c51trlr_closed
theorem c51trrl_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrl.values = true := by
  decide +kernel
theorem c51trrr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trrr.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c51trrl c51trrr (by decide +kernel) c51trrl_closed c51trrr_closed
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 2) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 2) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 21063101217
noncomputable def c52tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116d5c540005a397150000dab8a04000472e2810000d6d5c54002da2dac801540000a04002b5adac800000000600002a2d1ca8000b16b6b200000003281
noncomputable def c52tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595a2d6d701648b45b9caa28008b1b0164d6b5b5c05945ad6d7000b68e64e94530000403000a0001438002b5b593a000b16d64e80550116897
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d1c81168b6ad6d5168da2d8b5ad6b40040000), (unpackWindows 4 3 5 0x15455140028000), c52t⟩
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  decide +kernel
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 21063109217
noncomputable def c53tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc4cc31cffc0c03133cc433f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c53tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0b33c2cf0080f020fc08cfcd0c008c3cd3303403cd03f373002
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c53tll c53tlr
noncomputable def c53trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c0c3c030300ccc03cf00cc0030c00c30ce0c0383c0e0000f3003
noncomputable def c53trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff030fccc3f303fccfc3000fcc3c3cfc0c03c303f0cc03f
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c53t⟩
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  decide +kernel
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 21063117217
noncomputable def c54tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc400f1cffc0c031330c433f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c54tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c2cff0b3002cf00b3f0230f340fcd30034cc0d00f34cfcd
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c54tll c54tlr
noncomputable def c54trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0303c0c0c033300c3c033000c30030f03830ce0000f3003
noncomputable def c54trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc0c3f330fcc0ff33f0c003f0fc0f3f0330f0cc03f
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c54t⟩
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  decide +kernel
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  decide +kernel
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  decide +kernel
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 21063149217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c403f1300f730f0000c000f00c3c0c031
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0c00f3003000ff30cecc008300e0c338c003
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 21063173217
noncomputable def c56tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c73ff0300c403f103fc033f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0c00c3fce3000f30030c33b30020c0380ffd00ff4c3fd33ff433ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c56t⟩
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 21063181217
noncomputable def c57tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f1fc3c403f1cc3c400f10c3c4f0f1300c4f0f0fc3c030f0000c000f0cc3c3c031
noncomputable def c57tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff7c3fdf03f7c03d303f403fdfffc73ff13ffc40ff13cfc7f3f10ffc4c03d
noncomputable def c57tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c57tll c57tlr
noncomputable def c57trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03bf00ecc008fffdffff4300e0fff4cffdf3ff7f3fdccff4f3fd03ff73ffd
noncomputable def c57trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03fcc00cc0030c00c003f3ff3bf3ce0ff3833ce3c33bf0ce3cf3bffce
noncomputable def c57tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c57trl c57trr
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c57t⟩
theorem c57tll_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tll.values = true := by
  decide +kernel
theorem c57tlr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tlr.values = true := by
  decide +kernel
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c57tll c57tlr (by decide +kernel) c57tll_closed c57tlr_closed
theorem c57trl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trl.values = true := by
  decide +kernel
theorem c57trr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57trr.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c57trl c57trr (by decide +kernel) c57trl_closed c57trr_closed
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 21063189217
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c40ff00ffc33ff0cc3c033f0000c000f00c3c333f0
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300230ff40ffd33ff4c0fd00fc40ff1300f403fd
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c58tll c58tlr
noncomputable def c58trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff38300e0c33833ce03f083fc2cc30833c2ccf0b3fc2
noncomputable def c58trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc03f0c00f3003000fcc0ff
noncomputable def c58tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c58trl c58trr
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58trl_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trl.values = true := by
  decide +kernel
theorem c58trr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58trr.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 2) c58tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c58trl c58trr (by decide +kernel) c58trl_closed c58trr_closed
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 2) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 21063197217
noncomputable def c59tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c000f00c3c00cf0
noncomputable def c59tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc4c331cffc0c031330c4cf31
noncomputable def c59tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c59tlll c59tllr
noncomputable def c59tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330233ff73002cf008c3fd30cf4cf3d00ff40ffd
noncomputable def c59tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3383c0e0c33b3fc2cc30b3cc2ccf08300e
noncomputable def c59tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c59tlrl c59tlrr
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c59tll c59tlr
noncomputable def c59trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33030f00f3c0330c0c0c033000c3003cc00ccc03
noncomputable def c59trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330c30c3cc30f3f0303c0ccf030fc0cc0c3
noncomputable def c59trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c59trll c59trlr
noncomputable def c59trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fcff0c003f300fccfc3cf30cc3c303f0c3fc3
noncomputable def c59trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f00cfcc33f03cfcc0ff
noncomputable def c59trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52287) c59trrl c59trrr
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c59t⟩
theorem c59tlll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlll.values = true := by
  decide +kernel
theorem c59tllr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tllr.values = true := by
  decide +kernel
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c59tlll c59tllr (by decide +kernel) c59tlll_closed c59tllr_closed
theorem c59tlrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrl.values = true := by
  decide +kernel
theorem c59tlrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlrr.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c59tlrl c59tlrr (by decide +kernel) c59tlrl_closed c59tlrr_closed
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trll.values = true := by
  decide +kernel
theorem c59trlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trlr.values = true := by
  decide +kernel
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c59trll c59trlr (by decide +kernel) c59trll_closed c59trlr_closed
theorem c59trrl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrl.values = true := by
  decide +kernel
theorem c59trrr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trrr.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52287) c59trrl c59trrr (by decide +kernel) c59trrl_closed c59trrr_closed
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 22343045217
noncomputable def c60tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002cc3c4f0f1fc3c400f1000c0c031f00c430f1
noncomputable def c60tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc003f300fc30033c03bf00e3000f3003
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c60t⟩
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  decide +kernel
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 23623045217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0033308c0e300cc0203080f100c3031c3c70c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 711053537
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c003c00c0c3003c3031
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333038ccef33b0cdffc700d0334c02
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 1) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21191077217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcce00cf0333008c0ec0340cdc334cce
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 711093217
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c43330000c3303000cc33330
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033cc038330eccc3b3002303340ccd33334300e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1991101217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cd300bcc2
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3271101217
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc703100c0c3000c4331
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc203370cd300bcc2
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 4551101217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038033c0cccc2c334002300bcc2
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 5831101217
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0cfcc2c334c023308c0e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 9671101217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f3130c7c3100c0c30c0c4331
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff308c0ec0cfc0203370cd3008cc2
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 10951101217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30c0c7331
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ec0cccc2c334c02f00bcc2
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 12231101217
noncomputable def c71tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2df3cfffec377cf3fffb02df20fffec0b7cff9ffb0ddf3fe7fec377c83fffb02df2007fec0b7cf3fcfb02df3fff3ec0b7c8000fb000000000600a6480001802df20ff3ec377c801ffb0
noncomputable def c71tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cabfffe3c372affff8f02cabcffe3c0b2a83ff8f0dcaa0ffe3c372af3ff8f02cabfe7e3c0b2a801f8f0dcaa007e3c0b2af3fc8b8ddf3ffffec0b2a83fc8b82cabfff22e372aff9f8f0
noncomputable def c71tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789468676016) c71tlll c71tllr
noncomputable def c71tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x165fe4795405903f1e55000bf8f2f24002f1ceda9000bc8f2f2405dfe3cbc92a8a01f2e640007f8e7150155fe39c5400071ce2810000000ca0400039ce2810001c739c554530003e25
noncomputable def c71tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x516e007f99405bff9fe650177fff1d74002fffc75d2a8bfff1d7405b801fe65000bcff1d7400283fc75d2a8a0ff1d740597ff1e550165cfc7954bb973f1e552ee5ffc7954aa2f3fc75d
noncomputable def c71tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805578939989) c71tlrl c71tlrr
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c71tll c71tlr
noncomputable def c71trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc73a4e8002ff8e93a2a8a0000c08bbbffffe65000bfe39db4002800050e016fffff99545bf3ffe652eefcfff994bbb83ffe65016e0fff99545b83ffe65016fcfff99545bffffe65
noncomputable def c71trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ee40ff2aec05973fcabb0165fe3aaed45300004832de4000183c05903fcabb016fffc65c805bf3f19722eefcfc65c805b83f1972516e000e5c805bff919722eee0fc65c8bbbfff1972
noncomputable def c71trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25232468282) c71trll c71trlr
noncomputable def c71trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdde5cffd91cb797fff647dde40ffd91f7797f9f6472de40ffd91cb7973ff647dde4007d91cb797ffc6472de4007d91cb7903fc6470165fff2aecbb97ffcabb2de5cff191cb797f9f647
noncomputable def c71trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x145bffecccb2eefffb332cbbbf3ecccb016fcfb332d45bf3ecccb016fffb332c05b83ecccb516e0fb332c05bff8cccb016e003332d45b800cccb516ffe3332cbbb83ecccb
noncomputable def c71trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812186125895) c71trrl c71trrr
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805696424635) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1399085203045) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xffffcffc1ffff9f003ffff39fe03fcffe3cfc41f8ff91ff1dc7380018000), (unpackWindows 11 3 5 0x2ecbbba8b7016e5dc805900aa514c55140028000), c71t⟩
theorem c71tlll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlll.values = true := by
  decide +kernel
theorem c71tllr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tllr.values = true := by
  decide +kernel
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789468676016) c71tlll c71tllr (by decide +kernel) c71tlll_closed c71tllr_closed
theorem c71tlrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrl.values = true := by
  decide +kernel
theorem c71tlrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlrr.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805578939989) c71tlrl c71tlrr (by decide +kernel) c71tlrl_closed c71tlrr_closed
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trll.values = true := by
  decide +kernel
theorem c71trlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trlr.values = true := by
  decide +kernel
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25232468282) c71trll c71trlr (by decide +kernel) c71trll_closed c71trlr_closed
theorem c71trrl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrl.values = true := by
  decide +kernel
theorem c71trrr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trrr.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812186125895) c71trrl c71trrr (by decide +kernel) c71trrl_closed c71trrr_closed
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805696424635) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1399085203045) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 14791101217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16071101217
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc4c3100c0c30c0c4331
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff308c0ec0cfc0203370cd3008cc2
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 17351101217
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 22471101217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3103c70f10cc733100c0c30c0c4f31
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f303bc0ec0cccc203370cd300bcc2
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 23751101217
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 711109237
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1303303100c303030c00f1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc0ec0cc0f33c0bf023008302cc08c0e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 711109257
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 711109277
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33703100c0c3030300f1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 711109297
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 711109337
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33c40f1c3c7cf1303000cc030c3000c3030f0c3031
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fc3b30e3c3b033f03bf02303b30230083023c0830e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 711109357
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cdc0c40f100c0c3030330f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c0e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 711109377
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033403100c0c303033031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cc00e0c0b3023c0b00e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 711109437
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd30f303100c0c30f0c00f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3cc3b03303ccc0e0c0b3023c0830e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 711109457
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f1033703100c0c3030f3c31
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303ccf02f008302cc0bf02
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 711109477
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c40cdc33703100c0c3030f00f1
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 711109497
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333703103c7c3000c0c3030f30f1
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc3b033f0cc30ecc3bf02cc08f023038f0e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 711109537
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc0ff0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334ff1ffc700dc3c43f13ff303103c73f1
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c3b3023c0bf02300bc02cf34fcdff34302
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f338fce3c3bf0e333bfce
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 711109557
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b302303b0cdc3c40cdc0c403030c0c3c03c4c02
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 711109577
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00800d03370cdc0c40f100c0c3030f30f1
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f330380ce0c0b3023c0b0ce
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 1991117217
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3373f1c0370f1c0c40f10fc4ff0f3c03f003c003030c3c3033c3ff0
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f3ccc30f0ccf03330cf3333338c02303b3cd33343cd3f34fce
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 3271117217
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0fc40f1c3c700dffc3cf03fc3c3000c0c3033c3031
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fccccc330cccf333f38c0e3338fcd0f373cd300b033
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 4551117217
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ff000c7cf000c0c3033c0ff0
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xb3cd3f370cdc3c400d03343cd
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c93tll c93tlr
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f30f033c00fccccf330c3f0330f3803330380c20f0800e0338333
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 8391117217
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167558554530003b250012eac636005500002810000000ca0545980038d8001318c6360002c6ceaa800000000600a648000180001367562c0004d6318d8
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550e367172a8a01da66c0003aac483000118d920c00056364832a8a0000c08002800050e000158c6c940003ab1b252a8a01c6d354530000483
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73603877) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe36b3aaeac6b18c63100e31b380018000), (unpackWindows 5 3 5 0xaa514c55140028000), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73603877) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 10951117217
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3733cd03f34c0cd300c400f10cf373ff03cfc03ff00cfc00030cc0c0f0f0ccfc0fff0
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0fcfccc0f0f33ccf333303ccc3f33300cf3c020c0380c02cff3730020f0083333
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 16071117217
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff0c0c4cf000c0c30f0c3cf0
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3337ff133c7cf13fc700d
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f03bcceff38c02cf34fcdff34c0e
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33f0cc333cccff33
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 17351117217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf34ccd0f340cdc3c700dc3370313fc3ff033c003030c3c30f3c00f1
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ff03fccccf330cfcc333f3b0333038c023308fc23338333
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 21191117217
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f00f3c33cf03f3c0ff303c3c0f030000c330303ccc00cf0
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3373ccd3033430cdcc334c00d30c3400f13ffc0c03100fc4cf0d
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc30330c03830ce0f3383fcdcff3733cd30f3433cd03f373002
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cff3f3300cfcc33fccccc0f330f0cf3c330cccc3f33
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 22471117217
noncomputable def c99tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c033f0fc3c03cf03f3c0ff300c3c0f030000c330303ccc0f0f0
noncomputable def c99tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c40cf1333c7ccf1003c4c0f10ffc0fff0300c7c0f1
noncomputable def c99tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c99tlll c99tllr
noncomputable def c99tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd0c334c30d33c34c0cd33fc7cff1ff3c4c3f1f0fc4c00d
noncomputable def c99tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf37fccd00f34c3cd0f3373ccd03334cccdf3334fccd
noncomputable def c99tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c99tlrl c99tlrr
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c99tll c99tlr
noncomputable def c99trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e3cc38300ecc038330e0ff373fcdfcf340fcd33f373002
noncomputable def c99trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0cf33cecff38c033ffc3b30ce0fc3b3f0e3fc3b3cce
noncomputable def c99trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c99trll c99trlr
noncomputable def c99trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0f330fccf3f33cccccf333cf0cc03330cccff333
noncomputable def c99trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcffcf3f0fcff3f3ffccfc0f3f0ccff333f3ccfccf3f
noncomputable def c99trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c99trrl c99trrr
noncomputable def c99tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c99trl c99trr
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c99t⟩
theorem c99tlll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlll.values = true := by
  decide +kernel
theorem c99tllr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tllr.values = true := by
  decide +kernel
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c99tlll c99tllr (by decide +kernel) c99tlll_closed c99tllr_closed
theorem c99tlrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrl.values = true := by
  decide +kernel
theorem c99tlrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlrr.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c99tlrl c99tlrr (by decide +kernel) c99tlrl_closed c99tlrr_closed
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99trll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trll.values = true := by
  decide +kernel
theorem c99trlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trlr.values = true := by
  decide +kernel
theorem c99trl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c99trll c99trlr (by decide +kernel) c99trll_closed c99trlr_closed
theorem c99trrl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrl.values = true := by
  decide +kernel
theorem c99trrr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trrr.values = true := by
  decide +kernel
theorem c99trr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c99trrl c99trrr (by decide +kernel) c99trrl_closed c99trrr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c99trl c99trr (by decide +kernel) c99trl_closed c99trr_closed
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 711133537
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc0c3c03f33f000c0c300fc0ff0
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccefff4c02303bcce
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 711173217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc33ff0300c733f0000c330300cfc00ff0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330c03833ce0ff38cffd303f4c3fd03ff73002
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 711181217
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f038ccef338c02c0f40fdc3f4c0e
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3271189217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803d03f70fdc0c40f100c0c3000c70f1
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfc2c3083c2cf08c0e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 4551189217
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3000c40f1
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c00e0f0b3c23f08c0e
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 5831189217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40f100c0c30c0c70f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c033cf08fc2303b033
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 8391189217
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd333f4ccf1303c40cf1303f73330300c40330000c330300ccc000f1
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf300cc00cf3033f300e0cc3b33c200f0833c20c03b330e
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 9671189217
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40f13cc7f31c3c7c310cc703100c0c3030c7331
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf303b033c03f3c23f0bcc2f008cc20f0bfc2
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 16071189217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f40fdc3f40f1c3c703100c0c3030c403d
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc33b03300fffc2303b3c2c3083c23f080ce
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 17351189217
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf08c0ec3f70f103f703100c0c3003c4c02
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 18631189217
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083c2c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ff3ce3f38c0e3f0bfc20f3bfce
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 21191189217
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc3031f3c03f000c0c3033c33f0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd0ff73fdffc703d0fc73f13fc40fd
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bfc23038cce0f0b3c23008cc2f308fc2
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 22471189217
noncomputable def c112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fdffc73f13fc703df3c70f133c703100c0c3003c43f1
noncomputable def c112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0ccccef33b03f3038fc2ff083c2330bcc2cf0bc0e
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c112t⟩
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  decide +kernel
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 711197237
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ccc00c0c30c033ccc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c3f4c0230383f3
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 711197257
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c0ec0cfcf3
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 711197277
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c7ccc00c0c303330031
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300b00e30383f3
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 711197377
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7ccc00c0c303333031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccf0e303830ecc3b033
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 711197477
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7cfc00c0c3033f3031
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0333008c0ef0383f3
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 711197537
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc031cfff0fffc33ff0f3fc03ff03ffc0cff33ff03c3f00ff0000c330300ffc333fc
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff303fcc3ff30cfcc3fce300cf33f30c038cffdcc008c3fd03fc4c0fd03ff433ce
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 711197577
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7cfc00c0c3033f3031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccfce30383cecf3b033
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c120M : Machine 4 := unpackMachine4 1031053237
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f373cd300b03103c400c00c0cf003330f1
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1031053257
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f373cd30080f1c3c40cc00c0cf0c0c400d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1031053277
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0ccc020f373cd003b03103c40cc00c0cf000c70f1
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1031053337
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1c0330c031303c430f0cc3c0c330000c00330f0cc000cc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30e300cc330e0c03b300e3cc38c3cdf0f37fcf1cf3c4fcf100f373002
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1031053377
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f10f333ccc0c43f1
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc08c020c0b302ff340020f373cd3f37002
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3ff38033333bcce3f3b033
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1031053397
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c4c031003c40ccc0033300ccc33303cf0033c30cf00c3c00030c00c300f0cc3c33cf0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333300cc03330f33830cecc33b3cce0c038c3cdcc008c30d30fc4c00d00f37300e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1031053437
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c0f0c3c03f0cf000c0c30f0c003c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf34c023038ccdc3c40cdc3343cd
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1031053457
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1f3c00fc00c303033c30fc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008c0ef038fcd30343cdcf37fcd
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1031053477
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cdcf34c02c0c40f100c0cf003f30f1
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1031053537
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c43fc00f00fcc3f33fc
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c129tll c129tlr
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfceff38cce3008c0ef338fcd0f373cdc0373f13fc7ff1c337fcd
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1031053557
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038ccecf3700d0f34c020fc40f1c3c40fc00c0cf0c0c73f1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1031053597
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c40ffcc3ff003fc003f300fcc0ff33ff003fc03ff00cfc000300c3c330f0ccfc3003c
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc3f303fccc0f30ff38c03300fcc300e33f37300230f340ff13033403cd03f3433ce
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1031061217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3cd03343cd30080f1c3c403100c0cf0c0c400d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1031069217
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf0c0c70f000c00f033c00f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccce033b0cef3380023008fcd0f373cdff34c0e
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 25351077217
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c0cd003c40ff100f373ff003fc03ff00cfc000300c3c330f0ccfc0c031
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffc0ff300fccc3f3300cc300e0cf383fce303cccff3
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1031093217
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d26c9a82a9f49b26a0aa7b26c9a87a9e98b26a0002b26c9a87a9ec9b26a1ea78009898000a98b26a0aa2800989800000000600000326c1802a9e0026260aa7a62c9a8
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14f545937b10155364dec54f501317b10001364d8554f50000a250155164dec40004d83281015404c585405500002812a9e00526a1ea780149a80000000ca040004593615
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106633669032) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa280003027a9e0000c094f5029363d53d5364d8f4055029363d53d40001f44055459363d53d5164d8f4055013163d01540a4dec54f502937b153d404c58f40554d9363d
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1453000048353cc000120caa7801454e2a9f49b1539ea7d26c54e7a9e0051539ea7a62c54e2a9ec9b1539ea78009546000ac9b1438002d26c50e2a9e98b1539ea7b26c54e
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440237565873) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa02939b27164c098d26c64d898b00048000), (unpackWindows 7 3 5 0xf53caa7a9ea015455140028000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106633669032) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440237565873) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1031109217
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0c0c40f10fc33f000c0cf0f3c0ff0
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f3700dcfc4ff1ffc70cd
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303830ecc38f02f008302cc0bf02
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcffce333bcce3f3b033
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1031117237
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8039983c04200e660f01085e5983c842095660f00085e5983c842179660f210d0009aa8002095660f0ac28009b98000000006000005e598147b0a0026e60108255983c
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1580000a060f6000028104200073592108001cd6484340002bc000826f2d6404209bcb590108012ad64043404deb2210d0137ac8842004ab59210826f2d64
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269893990460) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xac280003027b0a0000c0810826f57e9842004d5fa400826f57e984209bd5fa410800157e984200055fa60f60000e25015804de4560f6013791583d8002557410801357e9
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x41e00732ce107801ccb3000a9bcb2cc107a6f2cb3841e9bcb2cd8530000483041e04ab2cc1078137656841e000195a1078009656841e04dd95a107812acb3
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe01374de404a80048000), (unpackWindows 11 3 5 0x108401080010841e083e0f600ac7b0a56140028000), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269893990460) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1031117257
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5542d6b3501556b5acd405501338150000000ca0400059a32810155385acd40005ad57142a8a00266600005acd1800000000060000042cd18000013855c500550000281
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13859aec0005ad66bb000a99c2aac002c2d6aab000b6b5aaac002c2cd50e000b6b35438aa28000302001d0b5ad540075ad6b55000a00014394530000483
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1919355733) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad685ad3858099a670b59b0b340048000), (unpackWindows 4 3 5 0x15455140028000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1919355733) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1031117377
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1553856cd405556d5b350000000ca0400055b3281015404ce05400042ad99800016ab666000056d5714000000006000004e157142a8a00266600550000281
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34e156bb000d5b55aec002a670aab000b0adaaac002dab6aab000b0ab5538002daad54e00010ab8c080005aae302000a00014394530000483
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d5b42b6adab3854099a670b55b0ab40048000), (unpackWindows 4 3 5 0x15455140028000), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1031117397
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55013171501540000a0400000032810000c48ca040003293614000000006000004d891800001174d850aa28009898
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cd949ab0000e9b120c000526c483000a98ba6ac002cd8950e015549b2894aa28000302000a00014394530000483
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878276133) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26ca32938ba604c5317526c74d936240048000), (unpackWindows 4 3 5 0x15455140028000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878276133) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1031117477
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdd56176bcd375585daf34fd56176b4d375585dad00fd56176b40001585daf1fa98009a980001585dad0aa28009a980000000060000056177946ea60026a600dd56176b4
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd37404d67040fd01359c1015404d60575350000c25037404d67074fd03177cc01540000a074dd03177ccd3f5585daf00dd03177cc03f40c5df300000003281
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68004443836) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fa6a6b0d5e001e9ac3578006a6b0d5e6ea60025559fa980095566e9a9ac3578aa280003027ea60000c0b4fd013584dd37404d61340fd013584dd3f40002784002800050e
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e9e9ac2fadfa7a6b0beb6e9a9ac2fadfa6a6b0beb001e9ac2fadba98018bab7ea60062eaf53300004837e9e00635794530000483000a9ac2eac006a6b0beb
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900388912478) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59325503565) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x18026a9ac00048000), (unpackWindows 16 3 5 0xd3f407eb4dd01ba7ea6dd4dfa7b74f001efd35ba6800d015455140028000), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68004443836) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900388912478) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59325503565) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1031117537
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404ce05405500002810000000ca0400055e328100015655e500004e157940000000060000032af18000010abc600aa28009998
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a670aab514c000120c002b2acaab000b0ab2aac002b2af50e015538558f4aa28000302000a0001438002c2af50e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906754621) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270ad595026699c2157b2af8558cab00048000), (unpackWindows 4 3 5 0x15455140028000), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906754621) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1031117557
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15899c2d540564e16b5500010abca040005aaf281015404ce054aa2800999801540000a0400042d5794000000006000004e1579400016b55e500000003281
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c2d6ab3000b6b5aacd4530000483000a99c2aac002ce16ab3000b38558f8002c2d563e01596b5ad54aa28000302000a0001438002dad563e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23155534677) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b42d69c2d6b5616ace15026699c00048000), (unpackWindows 4 3 5 0x15455140028000), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23155534677) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1031117597
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55013171501540000a0400000032810000d48ca040003693694000000006000004da91800001174da50aa28009898
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cdb49ab0000e9b520c000526d483000a98ba6ac002cda950e015549b6894aa28000302000a00014394530000483
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878280229) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26da36938ba604c5317526d74db36a40048000), (unpackWindows 4 3 5 0x15455140028000), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878280229) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1031133237
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330ff73fd300b03103c700c00c0cf033330f1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1031133257
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230383fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1031133277
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0ccc020ff73fdc03b03103c4ccc00c0cf000c70f1
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1031133337
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xac4aa6ab540158f02553cc00158f54d53cc0000ac0012ab540000502556db0000000000018000000559561800158500009c980000554d56db0
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xac00000281000150255656c0001554d5656c0159502553564000004aacab54000009aacab5401595000095640159554d53564
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 741328989012) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xac9aaca7d9000ac9aa79abd000ac4aaca7d9000009aadba9500000b2ac3281000ac00139a95000004aadba95000ac4aa79abd
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2b1f09aa6a9db2b1f00012a9db2b1f04aa6a9db0158f54d5682a000050000060e000055595660e0158f0255682a2b0a600000483
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23660974834434) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x5595654d560255654d53025539aaca4aaca9aa6a4aa6a0012a0000900000), (unpackWindows 5 4 5 0x158f000ac015850000500000), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 741328989012) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 3) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23660974834434) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 3) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1031133357
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3fdccf43fd30080f1c3c4ccc00c0cf0c0c433d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1031133377
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ec0ccc0ecff4c020c380f1c3c4ccc00c0cf0c0c43fd
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1031133437
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c7cf000c3c3033c3c3c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff4c02303b3fd33f7cfd0ff4ffd
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1031133457
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cfcc0c7c31f3c3c3c00c3c3033c0cfc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c0ecff4ffd33f7cfd0ff7ffd
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1031133477
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03bffdcff4ffd300b0f1c0c40f133f003033c3cf0f3f03fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1031133537
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcc0c43fcc3f0cfcf3f33fc
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c154tll c154tlr
noncomputable def c154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc703d
noncomputable def c154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccefff4c02303bcce
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trl.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trr.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1031133557
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3fdcff4c02c0c40f100c0cf033f30f1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1031133577
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403d30f0cfc00c0c3033c3031
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3383cecf38c0e0ff73fd30080ce
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1031141217
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cf0f3c3c31
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02303bffd0ff73fd3ff4c02
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1031149217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b033cff4c02303b0f1c0f703100c0cf003c43fd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 4871157217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033333f00ecff4c0230380f1c3c403100c0cf0c0c43fd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11271157217
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033333c30e3008c0ecc3b0f10ff703100c0cf003c73fd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 17671157217
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03333fcc0efff4c02f03b3fdc3c43fdc0c403033c3cf003c4ffd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 22791157217
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303333ff3fd3008c0e03c70f100c0cf0c0c43fd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1031173217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ff0cffc0c0310cfc333f0000c030f0cc3c00ff0
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc300e0cf383fce03ff4cffd303f403fd30ff73002
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1031181217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1f3c43f13fc40f1c3c7cf000c0cf0c0c4cf1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b033333bcce3f38c023038ffd0ff73fdfff7c0e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1031197237
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccc0f3000cccffc0000cc03330ff033fc330f0000c030f003fc03ff0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff1cffc70ff1c03c40ff133fc73fcc300c4cfcc03f330fcc0ff3000f1
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf3b300233ff7cffd0c03bc3fd03ff703fdf03f403fd30ff70ffd
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcccff303fcf0ff30ffcc33f3ccfccffce0ff3b3fce300ccf3f3
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1031197257
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd03fc4c031003c4c0fd03f303ff0cffc330f0000c030f003fc0cfcc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff303fcc33f3ccfcccff30ff38300e0cf38cffd03ff70ffdcc008c033
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1031197277
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1cff30c03133f300fccc3f303fcc0ffc30ff033fc330f0000c030f003fc33ff0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff40ffdc0ff7c0fd00ff4c3fdc03f73ff1003f4cff103fc70ff10ffc4c0fd
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f383fce03f3b33ce3cf3b0fce30f3803cec0f3b300233ff7cffd0c03833ce
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffccfff333fcc0ff3c3fcc3ff3ccfccc3f30cfcc03f33ff38c033c0fccf3f3
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1031197337
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f300ff000f30c3cccfcc030f0000c00f300fcc330f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f4cf3d303f40cfd03fc4cff1003c40cf130fc4c03d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcecff3b3cce0cf3b33ce0c0383f0e30ff4cffdcc00b30ce
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf33f303fcc3ff3cf3cc03f30c3cf30f30f3cc33f3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1031197377
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff4c3fd03ff4c0fd003c40ff100ff4cfcccffc00fcc03fc000300c3c330f00ffc0c031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff333fcc3ff3ccfccc3f30cfcc0ff3300cc33ce0ff3b3f0203c083f020c03803f3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1031197397
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f30cccc00f30c3cc033c00ff0000c030f0cc3c00ccc
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4c0fd333f403fd300f4c33d003c403f103fc4cf3d
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333303cccc03300ccc33330f33833cecc008300e0c3383fce
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf33f303fcc3ff30f3cf3cf3cfccc30f3cc3cc33f3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1031197477
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd003c40ff1303f40ffc33ff330f0000c030f003fc0c031
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcc3fcecff3833cecc008300eccf38c033
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1031197537
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff400f133ff0c03103fc43ff0cffc330f0000c030f003fc00ffc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcc33ce0ff3b300203ff4cffd0c038c033
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1031197557
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff0cffc0fff00ff0000c030f0cc3c00ffc
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff73ff1003c40ff10ffc4c0fd
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3b300203ff4cffdf3ff4300e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcc3ff3cffccf3f3300cc33f3ccfcc0ff3
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1031197597
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff4c031003c40ff103fc00ffc000c030f0cc3c0cffc
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff30cf383fce33ff730020c038c033
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 8839093217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c400cd003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0333003f300e0cc3b330e0c30b30c203334cccdcc008300e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8839117217
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc400f1cccc0c031330c43c30cf0c33030000c03030030c03330
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3080cc2ccc0800c20c308cccdcc008c0cdc0c3400cd033373c02
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc333300cc0c33330cc3c0e0333b33c2cf30833c20c038ccce
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf3333ccc0f00c3cc30f0003cc00fcccccc0f3333cc0c0f
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 8839173217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10ffc33ff0300c433f0ccfc33030000c0303000fc00ff0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ccc00f0c03833ce0ff3b30020c3080ffd303f4c3fd33ff730c2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8839197217
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf400fd33fc40cf130fc4c03d300c43f30cfcc33030000c0303003cc000f1
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080fc2cc00b0ffd33ff430c230ff403fdc0ff70cfd303f40cfd333f40ffd
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f3cff380fce33f38c03330f3b3cce00f383f0ecff08300ecc33b33ce
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3f3ff33003cc3cf33fcf33f303fccc3f3cf3cc03f30cfcc3ff3
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 12679093217
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000dcc3c4f0f1fc3c7c031003c7c030000c0c030300c430f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0ccc00ff0338c0330c0cff00e00338300e0c30b30c23c038c0ce
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15239093217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf13033400f1303c40cf10ccc33330000c3303000cc0c031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc330eccc38c033cc308300e3333730020c30b300e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 15239101217
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 15239117217
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6df1ef7f001b63e3dfc006df1fc7e02d37c7f1f8006dbdef7f02d3601f1f8006dbdfc7e000000000600b0d800018001b601f1f80b4dbdfc7e0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a0f8fe6d000cfe3f9b40033defe6d000dc7bf9b40030f8fe6d0018f7f313400671fcc4d01540000a0400000032812a9801f31354580003e6d
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29460330480) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3dfc99b0001c7f266caa2800981a000bcc5e8a94530000483000a00014380550f936162a8a0000c080003f933020001cc5cc080003f93616
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x168fe6377c0030f98ddf01683e6377c0033f98ddf000cf7f373c00371fcdcf01543e62ecc0003f98bb32a8a01f270c002f1fc9d3
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1398011858343) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24225840749) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c7f1efe007c7f303e61fc78f8fe3def7bc0018000), (unpackWindows 7 3 5 0x2d145800aa000c55140028000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29460330480) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1398011858343) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24225840749) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15239173217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f73ff0300c400f1ccfc00ff0000c330300cfc03ff0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc33ce0ff38c0330c30b30c203ff4cffdcc008300e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 15239181217
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce330bcc203f70fd3008c0e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 19079093217
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c7cf100340f100c3030c0c70f1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330cc0cef308c0ef03b0ce
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 21639093217
noncomputable def c186tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c186tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031ccfc03ff0cffc33cf00c3c330f00f3c033f0
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c186tlll c186tllr
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d333c4c3f133fc4c0f130cc4cf31003c40cf1
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3333403cd30f34c0cd30c34cf0d003340ccd
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c186tll c186tlr
noncomputable def c186trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf083cc2cf30833c2cfc0830c2cc00b3c02ccc0b30c2
noncomputable def c186trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e0cc3b330e0fc383c0ecff08300ecc03b3c0e
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c186trll c186trlr
noncomputable def c186trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf330ccccf33303ccc033cf33b33cecff38cc33
noncomputable def c186trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcccff30ffcc33f33fccc03f330fccf3f
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlll.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllr.values = true := by
  decide +kernel
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrl.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrr.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trll.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlr.values = true := by
  decide +kernel
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrl.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrr.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c187M : Machine 4 := unpackMachine4 21639117217
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c000f00c3c00cf0
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003403f100034cf31cffc0c031330c400f1
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cf0d00f340f0d030370c0d330370f0d
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330830c2cc30b3f0233f373002cf00800c2
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f03800ce3033b3fc2cf30b33c20ff08300e
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330cf3033030ccc033333383cce000cc3033
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f333fcc3f33cf0cc0f3333ccf3f33
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f030fccc3f03cfcc0ff
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 21639173217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fdcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033300fc300e0cf383fcecc00830c230ff40ffd33ff730c2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 21639197217
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1cffc0c031003c40ff0000c030f0cc3c03ff0
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c233ff730020c3080ffd00ff703fd30ff70ffd
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f333f383fce300cc33ce0ff0b3fc20c0380fce
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03fff3ff303fcccff30ffccc03f
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 25479093217
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdff3c400cdcf3c40cf10f3c4fcf1303c4c031003c4c330000c00330f0cc3c0f1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3ccc03f300ccc3cef0f3830f3fcc38330e3cc38300e0c30b30c2cc03803ce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 2503045237
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf303b03333cc0f1c3c40cc00c000cc0c4c02
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 2503045277
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f0330038c0e33cc0f1c3c403100c00ccc0c4c02
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 2503045297
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc0cccf3003f0f1300b03100c00cc03c4c0e
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 2503045337
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c7c0f1003c4c0f1033c400ccc0330c330000c00330f0cc0c031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3f30f3300cc30f300f3c330e3cc38300eff3c73002cc03bf30e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2503045357
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03c3cfc0cccc23038cf3c3c733103c703100c00cc0cc4c02
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 2503045477
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cc0ec0cccf303c70f100c00fcc0c4c02
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 2503045497
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c7cf1c3f303100c303003f00f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf3f03b03333ccc0f
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 2503045577
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2c3c4c02030b03100c003c03f00f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3ccf3cf08c0ec0cc00f
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 3783093217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf1ff3c43cf1f03c40cf1cf3c4c031003c4c330000c00330f0cc0c0f1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3f30f3300cc30f300f3c330e3cc38300ec03373002cc03bf30e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 5063053217
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf033b03333cc00d30080f100c3031c3c4c0e
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 5063093217
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcf10034c0203c70f100c3030c0c4cf1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3033b0cec0cfcf3
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 5063173217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158d5a554ec0000ba50001568ca0405500002810000000ca0400055b5695000b1ac6aa0aad8011aa8000adac6aa000046ad1800000000060000036ad180000b1ab6aa0aa70017ae0
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15404cdc5caa2800999b2ab6005d558002c6ad50e2a9c00271394530000483000a000143805502356ed2a8a0000c0805502f5db9015408d62d405556358b556d40002374002b6ad50e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906886325) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5eb1a8235ab6b1ac5b5880118d5adab40048000), (unpackWindows 6 3 5 0xaad954e015455140028000), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906886325) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8903061217
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c700313fcc3ff30300c7cf300fcc30f30000c00f3033cc33f30
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d03c34c3f100fc703f1f0fc73cf13f3c7ccf1c33c4ccf10f3c7fcf1
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330020c03bfccdcf334fccd0c008cccdf33340ccd33c37cf0dc33343ccd
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cfcc3cc03cfc0f3f30ce300cfff0ecfc38ff0e0c33830f3
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200461) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200461) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 8903069217
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1975d9140c56679fb9045599e7ee40c55679fb90001975e2c40c50135fb9045559e7ee79ae0000d250000000ca0400055d761500233cbaea00000000180000a9abaea00064f2eba801540000a055fe0000d25
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8cf2e55e00189ab95780064f2e55eff340027958002800050ed73400279598af8009e56d7340000c095fe6679d4d2a8a0000c095fe5679d4d57f804d75379ae5679d4de6b999e7537fcd0000302
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963719212365) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15fe01359ebff340026a6f9ae01359eb2a8a0026a6f9a30000483015404d5c5f5cd0009a9b8abf3ccf99bfcd4f33e6662bf3ccf99a2afa6b3e66ff349acf9998afa6b3e66d7353ccf9994530000483
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x115667977f045559e5dfc0c5667977f8abf3ccf3cffcd4f33cf362bf3ccf3cc0c5567977f8abe9acf3cffcd26b3cf362be9acf3cd5fe66799eb57f959e67af9ae66799ebd7349acf3cf5cd4f33cf3
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963808618987) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697202118246) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6679acf204d6799a6b39e5c9ab80048000), (unpackWindows 14 3 5 0x22afb15f57f9cd73fcd6b9a00220030115018a015455140028000), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963719212365) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963808618987) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697202118246) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c206M : Machine 4 := unpackMachine4 8903093217
noncomputable def c206tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c206tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c331cfcc0c031330c4cf31
noncomputable def c206tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c206tlll c206tllr
noncomputable def c206tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd00334c0cd03334c30d33fc4c00d33034cf0d
noncomputable def c206tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0b30c2cf30b330233f373002cf00b3f02
noncomputable def c206tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c206tlrl c206tlrr
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c206tll c206tlr
noncomputable def c206trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ceccc383f0ecfc3b3c0e0c03b300e0f038330e
noncomputable def c206trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333cccc0f30c3cccc33ccf3b3fce300ccc333
noncomputable def c206trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c206trll c206trlr
noncomputable def c206trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f33fcc3ff3cffcc33f30f3cf3cf330fcf33f3
noncomputable def c206trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3ccccf30c3ccf0f3033c03cf
noncomputable def c206trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c206trrl c206trrr
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c206t⟩
theorem c206tlll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlll.values = true := by
  decide +kernel
theorem c206tllr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tllr.values = true := by
  decide +kernel
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c206tlll c206tllr (by decide +kernel) c206tlll_closed c206tllr_closed
theorem c206tlrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrl.values = true := by
  decide +kernel
theorem c206tlrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrr.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c206tlrl c206tlrr (by decide +kernel) c206tlrl_closed c206tlrr_closed
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trll.values = true := by
  decide +kernel
theorem c206trlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trlr.values = true := by
  decide +kernel
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c206trll c206trlr (by decide +kernel) c206trll_closed c206trlr_closed
theorem c206trrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrl.values = true := by
  decide +kernel
theorem c206trrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrr.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c206trrl c206trrr (by decide +kernel) c206trrl_closed c206trrr_closed
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 8903101217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10655c540005e197150000cab8a04000432e2810000c655c54002de0cac801540000a04002b18cac800000000600002a6f0ca8000b0632b200000003281
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595e0c65701649bc199caa28009b9b0164c63195c059418c657000b78664e94530000483000a0001438002b19593a000b06564e80550137817
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0c8137832ac6553785e0c8318c6300048000), (unpackWindows 4 3 5 0x15455140028000), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 8903109217
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334c00d30fc4cff133c34c031003c43f30000c00f30cfcc00cf1
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc08300e0cc0b33020fc083c02cf008300230f34cfcdcc0080302
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf30f3cf30f3303cc30f3033ccc03333ccf33cecc33b3ccecff3800f3
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcfcffcc03cf30f3c0ff333fcc33f300fccc3f3ccfcc3ff3
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 8903117217
noncomputable def c209tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c209tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034ccf130fc4cff1003c4c0f1330c4c33133cc40cf1
noncomputable def c209tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c209tlll c209tllr
noncomputable def c209tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02ccc08c3cd33f373002303340ccd30c34cf0d00334cccd
noncomputable def c209tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc383c0ecf038330ecff08300ecc30b3cc2ccf0b300e
noncomputable def c209tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c209tlrl c209tlrr
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c209tll c209tlr
noncomputable def c209trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33cf0cc3033cc0cccc33ccf3b3fcecfc3b30cecf338c033
noncomputable def c209trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc0f30c3cf30f333ccc3f3330ccc3333ccccf3f33
noncomputable def c209trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c209trll c209trlr
noncomputable def c209trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff33003c0ff333fcc3ff330fcc33f30f3cf3cf300fcf33f3
noncomputable def c209trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf3033c0ccf30c3ccf0f0033ccccf
noncomputable def c209trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c209trrl c209trrr
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c209t⟩
theorem c209tlll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlll.values = true := by
  decide +kernel
theorem c209tllr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tllr.values = true := by
  decide +kernel
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c209tlll c209tllr (by decide +kernel) c209tlll_closed c209tllr_closed
theorem c209tlrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrl.values = true := by
  decide +kernel
theorem c209tlrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlrr.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c209tlrl c209tlrr (by decide +kernel) c209tlrl_closed c209tlrr_closed
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trll_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trll.values = true := by
  decide +kernel
theorem c209trlr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trlr.values = true := by
  decide +kernel
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c209trll c209trlr (by decide +kernel) c209trll_closed c209trlr_closed
theorem c209trrl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrl.values = true := by
  decide +kernel
theorem c209trrr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trrr.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c209trrl c209trrr (by decide +kernel) c209trrl_closed c209trrr_closed
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 8903149217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f40cf130fc4c03dcfcc0c031000c00f300fcc000f1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cfcfc3b30cecc008300e0fc38c033
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 8903173217
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc03cf0cf3c003f0cfcc030f0000c00f300fcc330f0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c3f103fc4cff1300c400f103fc03ff0cffc00cf1
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc38cffdcc008300e00ff4c3fd303f40cfd333f40ffd
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c30f3cc3cc03cf0ff3b3fcecf33833ceccf38c033
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 8903181217
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c4c031f00c400f1cfcc0ff30000c00f300fcc3ff30
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc403f130fc7c3f1cf3c4fcf1fc3c40cf10f3c7fcf1
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c212tlll c212tllr
noncomputable def c212tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f73ff13ffc7fff133fc7cff13cfc7f3f103fc43ff1
noncomputable def c212tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7ccfd0f3f73cfdf03f40cfd33cf7cf3d303f4ccfd
noncomputable def c212tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c212tlrl c212tlrr
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c212tll c212tlr
noncomputable def c212trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff7f3fd03ff4cffd0cff733fd00ff4c3fdf0ff4f3fd
noncomputable def c212trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3bf00e0fc38ff0ecc008300ecfff4fffdffff4f00e
noncomputable def c212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c212trll c212trlr
noncomputable def c212trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3bfcce0cf3b33ce0f33b3ccecc338f0cefc338fcce
noncomputable def c212trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3f30f300f3cc3cffff38c0330ff3b3fce3ff3830f3
noncomputable def c212trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c212trrl c212trrr
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrl.values = true := by
  decide +kernel
theorem c212tlrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrr.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c212tlrl c212tlrr (by decide +kernel) c212tlrl_closed c212tlrr_closed
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trll.values = true := by
  decide +kernel
theorem c212trlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trlr.values = true := by
  decide +kernel
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c212trll c212trlr (by decide +kernel) c212trll_closed c212trlr_closed
theorem c212trrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrl.values = true := by
  decide +kernel
theorem c212trrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrr.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c212trrl c212trrr (by decide +kernel) c212trrl_closed c212trrr_closed
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 8903189217
noncomputable def c213tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c213tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c213tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c213tlll c213tllr
noncomputable def c213tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008ccfd30ff4cffd003f4c0fd330f4c33d33cf40cfd
noncomputable def c213tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cf30803c20cf0b30c2ccc0b3f020c3083cc2
noncomputable def c213tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c213tlrl c213tlrr
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c213tll c213tlr
noncomputable def c213trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33b330e0fc3b3f0e0f03b3c0ecff08300ecc038330e
noncomputable def c213trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f333cccc0f30c3cccc33ccf3b3fce300ccc333
noncomputable def c213trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c213trll c213trlr
noncomputable def c213trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303c3ff3cffccc00f0cfcf33f30f3cf3cf330fcccff3
noncomputable def c213trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c0ccf33c3c00cf3033ccccf
noncomputable def c213trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c213trrl c213trrr
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c213t⟩
theorem c213tlll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlll.values = true := by
  decide +kernel
theorem c213tllr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tllr.values = true := by
  decide +kernel
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c213tlll c213tllr (by decide +kernel) c213tlll_closed c213tllr_closed
theorem c213tlrl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlrl.values = true := by
  decide +kernel
theorem c213tlrr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlrr.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c213tlrl c213tlrr (by decide +kernel) c213tlrl_closed c213tlrr_closed
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trll.values = true := by
  decide +kernel
theorem c213trlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trlr.values = true := by
  decide +kernel
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c213trll c213trlr (by decide +kernel) c213trll_closed c213trlr_closed
theorem c213trrl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trrl.values = true := by
  decide +kernel
theorem c213trrr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trrr.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c213trrl c213trrr (by decide +kernel) c213trrl_closed c213trrr_closed
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 8903197217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e33ff730020c038ccfd33cf4c0fd033f4c3fd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3ccc033cf33b33cecff3830f3
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 11463045217
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0c0b3023c0b0f100c303103c4c02
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cff30f3c3f303cf0f333cf3f3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 15303045237
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff303b03333cc0f1c3c4ccc00c300cc0c4c02
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 15303045277
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff033c038c0e33cc0f1c3c403100c0cccc0c4c02
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 15303045377
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0330c3b30e33cf0f1300b03100c0ccc03c4c0e
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15303045477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30ffcc0ec3c4c02c0c403033f3cfc03c7c0e
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 17863053217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b03333cf00d30080f100c3031c3c4c0e
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 17863093217
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf130cc4c031330c400f10ccc33c3000cc33030000c030300f0c33330
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc20c03b3302cc00b3c02cc308c0cd03334c30d30034cc0d00334cccd
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cccc0f3300cc33ceccf38cc330f33830cecc338330e0f03b3c0eccc3b3cce
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff330fcc33f30ffc33f3ccfcc3cf3cc3ccccf3cf3ccc03f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xcc3300), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 17863173217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd03fc4c031003c4c03d0ffc333f003fc330f0000c030f00cfc33ff0
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff30ffc30f30ff38c033cc3cc30cecc33b300203ff4cffd0c03833ce
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 21703061217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c40ff1300c7fff0000c400f1cffc3cff00ffc30ff0000c00ff033fc0fff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd00f3700cdc003400cd30334fff1fffc43ff133fc7cff1cffc4000d
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03833ce0c008ffcdfff3730020ff34cfcdf3f340fcd30f37c3cdc3f373fcd
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0ffc03ff0c3cf30f3c0ffcffcefff383fce3cf3bf3cecff38c033
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 21703069217
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6266f556514c000120c002800050e2a8a0000c0b9ac000030262b800275380004df561557340003094055000028100000000600002a66faa80000000ca040c50133e3d
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62b899c6fac0c54e378f300191bc6eac0005e378b3573404ce38c05501337972a8a002666c0005e29483000094a520c000452948300011bc520f9ac000999b
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3677297312899) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178de71b81338de299c5337de298a5294a40048000), (unpackWindows 9 3 5 0x315c5735cd60006018a015455140028000), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3677297312899) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 21703093217
noncomputable def c225tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c225tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c43ff0cffc0c0310cfc333f0cc3c03cf0cf3c00ff0
noncomputable def c225tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12528) c225tlll c225tllr
noncomputable def c225tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c340ff133fc4c00d033c4ccf133cc400f1303c4c3f1
noncomputable def c225tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0080fcd33f3730023333403cd00334c0cd03334c3cd
noncomputable def c225tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c225tlrl c225tlrr
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c225tll c225tlr
noncomputable def c225trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b300e0f03b3c0eccf0b3fc2cfc0b30c2cf308300e
noncomputable def c225trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccf3fce300cccc330cf3b33cecfc3b30cecf3383fce
noncomputable def c225trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c225trll c225trlr
noncomputable def c225trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff30ffccc3f30cfcf33f3333cc3cf3303cc30f3cc3cf3cf3
noncomputable def c225trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0fff33cfcc0ff300fccc3f30cfcccff
noncomputable def c225trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c225trrl c225trrr
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c225t⟩
theorem c225tlll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlll.values = true := by
  decide +kernel
theorem c225tllr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tllr.values = true := by
  decide +kernel
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12528) c225tlll c225tllr (by decide +kernel) c225tlll_closed c225tllr_closed
theorem c225tlrl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlrl.values = true := by
  decide +kernel
theorem c225tlrr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlrr.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c225tlrl c225tlrr (by decide +kernel) c225tlrl_closed c225tlrr_closed
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trll.values = true := by
  decide +kernel
theorem c225trlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trlr.values = true := by
  decide +kernel
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c225trll c225trlr (by decide +kernel) c225trll_closed c225trlr_closed
theorem c225trrl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trrl.values = true := by
  decide +kernel
theorem c225trrr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trrr.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c225trrl c225trrr (by decide +kernel) c225trrl_closed c225trrr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 21703101217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116d5c540005e397150000dab8a04000472e2810000d6d5c54002de2dac801540000a04002b5adac800000000600002a6f1ca8000b16b6b200000003281
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x595e2d6d701649bc5b9caa28009b9b0164d6b5b5c05945ad6d7000b78e64e94530000483000a0001438002b5b593a000b16d64e80550137897
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1c81378b6ad6d5378de2d8b5ad6b40048000), (unpackWindows 4 3 5 0x15455140028000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 21703109217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd003c40ff1303373ff0000c00ff00ffc0c031
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0383f02cfc0b330233f3730020cc080f02
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc03f330fcc30f30ff38c033303cf30f3
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03fff3ff303fcccff30ffcc03ff
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 21703117217
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ff0cffc333f0000c003f00cfc00ff0
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cfcdcc008c3cd03fc4c0cd333340fcd
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c228tll c228tlr
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ffcccff00ffc0ff3033cc03f3033fc30f30fccf3f33ccccc3fce300cc333303ccf30f3
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21703149217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd300f4c0fd30ff4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff300cc30f3cc3cf33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 21703173217
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff4c031003c40ff103fc03ff0000c033f0ccfc33ff0
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffc30f3cc3cc03ff0cf383fce33ff730020c038c033
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21703181217
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c433f1f00c400f13c3c4fff0fffc03ff0000c00ff0cffc0c031
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd30ff7fff1f00f4c0fd0ffc73ff13cfc7f3f103fc4fff1
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c231tll c231tlr
noncomputable def c231trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0cecc008300efc03b3ffd3fff7cffd03ff4cffd0fff7fffd
noncomputable def c231trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0ffc30f3cc3cc03ff3ff3bffce3cf3bf3ce0ff38c033
noncomputable def c231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c231trl c231trr
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231trl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trl.values = true := by
  decide +kernel
theorem c231trr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231trr.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c231trl c231trr (by decide +kernel) c231trl_closed c231trr_closed
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 21703189217
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c233ff7300230ff40ff1303f40ffd300c43ff0cffc333f0000c033f003fc000f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00fff30f3303fcc3ff300cc33ce0ff3b3fc203f083fc20c03830f3
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 21703197217
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330020c0380ffd303f4c3fd33ff4c031003c43ff0000c00ff0cffc00ff1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff0ffcf3ff330ffc33f3ccfcc30f30ff38c033cc3cc0ff3
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 24263045217
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff33ccc0ec0cc0ffcf08c020f080f100c3031c3c4fc2
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 7365277
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800233c7cf1300b03103c400c00c3030c0330f1
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 199365297
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038003300bcf10008c0ec3c703103c400c00c3030c030cf1
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 391365297
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e000cc0233c7cf1303b03103c400c00c3030c0330f1
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 519437297
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc002cc00800f1330c4c33100334cc0c30c303c30000c0303030030c031
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f00c3c000f0c0300c0f30c20c038c3023300b3c02ccc083c0e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 519493297
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4c00c300c400f10cfc00ff0000c0303000fc03ff0
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c300e0cf383fce33ff4c002303f4c3fd03ff73002
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 519517297
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd30008cf31300c4cc31003c4c00c330300c30000c030300f0c0cf0c
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c0f0f0c030f03b0003c3c0f3f02ccf080f023300b3c0233c08300e
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 4423365297
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c300ec000cc003003c40002000c0c00c300c73002
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8263365297
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00033000c3003003c73002000c0c00c300c4300e
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 9543365297
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c003300bc02303b003
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10823365297
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030003c300ec000cc003003c40002000c0c00c300c73002
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22343365297
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff00033000c3003003c73002000c0c00c300c4300e
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 23623365297
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c33133030030c000c0033030030c30c
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e0c30b30c20c03b3302033c73002cf00800c2
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c030c00f30030300f0003cf038330e0000cc003
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0030f00c3000ff03030f00f3c0300c0cc303
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 711413297
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf1f03c40cf1c03c4c031003c4c0f130030c330f0cc00330000c03030c0cc3c00c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300333cc3bf30e0cc38300ecc03b330ec0337fcf1003373cf1f33c43cf13f3c73002
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 711421297
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f313c330310cc4c0c0c3000c00c0c30c03330c
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0e00cf0333008cc2c3c40cdc337cc2
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 711501297
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c03303100c0c3000300f1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0e333bccec3f4c02ffc703d03f4c0e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1031373297
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c400c00c00f0c3c300c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c023fc7ff1c034c0e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1031397297
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c400c00c00f0c3c300c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c023fc7ff1c034c0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1159373297
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x1000064c21b000000006593134014a5e001964c4d01d297800659313405e054a0000063850000014001931b280000000000000c00a5e07800000030000014a0000063850a5e054001931b28
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x14a5e00000007994a5dd2800196573114a5e001931b4155d29780064c6d0550000006593131404000000064c6d01500014a00000014057815280000005010000000000031404000528001965731
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 747038986263005292) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x2978100006593088000014000000a0e2978150000002838000040001964c225dd2976593137604014a1400000060214a5e000000355e5d2978000000d5790052976593137606054a14000000602
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x5e040800001964cc014a3800000191b81528e000000646c00102000006593374a5dd01964c2938014a5c0000660665e054a00001930e8000014065930a4e14a5dd01964c2939774a5c000066066
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90709709704250) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2101342642540387941) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 6 0x65900001901964c00064c000000), (unpackWindows 14 4 6 0x74a5e014a5e074a5dd14a5dd5dd29700529729781529781000001029774a5e054a00014a000005000000), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 747038986263005292) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 3) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 3) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90709709704250) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 3) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2101342642540387941) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1159437297
noncomputable def c253tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c333f3030030cc0ccccc00f30000c003300ccc03f30
noncomputable def c253tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff1000340cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c253tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c253tlll c253tllr
noncomputable def c253tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0d30334c30d03c370f0d33034030d300340c0dc3037030d
noncomputable def c253tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc30b3f0200308c0c2cc00b3c0233334c3cd33f373302
noncomputable def c253tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c253tlrl c253tlrr
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c253tll c253tlr
noncomputable def c253trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ecf03b3fc20c03b300e30f0b33c23330b3cc200f08cfc2
noncomputable def c253trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cecff380cce3333b3cce00338c0ceccc383f0ecfc3b30ce
noncomputable def c253trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c253trll c253trlr
noncomputable def c253trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccccc330f0cf3c33cc0cc0c33c00ccc0330c0cf0c33
noncomputable def c253trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcc0cf3c33cf03f3cfccc00f3ccccf0f330fccf00f3
noncomputable def c253trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c253trrl c253trrr
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c253t⟩
theorem c253tlll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlll.values = true := by
  decide +kernel
theorem c253tllr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tllr.values = true := by
  decide +kernel
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c253tlll c253tllr (by decide +kernel) c253tlll_closed c253tllr_closed
theorem c253tlrl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlrl.values = true := by
  decide +kernel
theorem c253tlrr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlrr.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c253tlrl c253tlrr (by decide +kernel) c253tlrl_closed c253tlrr_closed
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trll.values = true := by
  decide +kernel
theorem c253trlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trlr.values = true := by
  decide +kernel
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c253trll c253trlr (by decide +kernel) c253trll_closed c253trlr_closed
theorem c253trrl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trrl.values = true := by
  decide +kernel
theorem c253trrr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trrr.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c253trrl c253trrr (by decide +kernel) c253trrl_closed c253trrr_closed
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1159493297
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f4c00c300c400f10cfc00ff0000c0333000fc03ff0
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc300e0cf383fce33ff73002333f4c3fd03ff4c0c2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c255M : Machine 4 := unpackMachine4 1159517297
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc4ccf130fc4c0f1300c400f1033c40f0ccfcc0c00c03cc000300ccc333300fcc0cf0c
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30308cffdcc0080ffdc0ff4c3fdc3ff4ccfd033f70cfdc03f4c33d33cf400fd303f403fd
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3b33ce03f3803cecc33b3cce30f383f0e0cc3b330e0c038cfc20ff0b3fc2cc03b3f0e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff333fcc3ff303fcc33f3ccfcf0ff3c0fcf3cf300fcf30f3c00cc30f30f3ccc3f3
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 2503365297
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f1c3c4c0203303cc00c000cc033031
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf003c0cf0f3f3f303cf0f30fccff3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 10183365297
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f13008f310cc733103c730c3c3300c00c000c0c33031
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf3f33fcc03303cffc2f308fc2303b0f3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 11463365297
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0b33c2cf00800f1cc0080f02330c4cf0c300c4c00c000c00c3033030cf31
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff303f3f0ff3c0fcc33f333fcf0f33303cf00330c0383c0ec30ccccf3
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 23047397337
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c733103c4f0cf03030ccc33f0c
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f020308ccdf3c40cdc337ccd
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cfcf0ef308c0ef03bf0e
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 135437337
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030033730020c038c031000c030303003000f1
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 199437337
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd033c400f1303c4ccf1300303330cccc33030000c0303000cc0c031
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0f330ecc038330e00c0c0cc23330800c233337300230308300e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 391437337
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3133030c30c300c43c30000c03030030c0c00c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc308300e0f03b3c02003c400cdcc00b3302
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 455437337
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4c30c300c40c31300300c0c000c030300f0c0cc0c
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f30c20c0383c0ecf0083302003c400cdcc00b3302
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 519437337
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130c30c031330c4c00c000c030300f0c0cc0c
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cc308300e0f03b3c020033730020300b3302
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 583437337
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4c33130030cc0c000c030300f0c0c30c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030f03800030300f30c2cc00b3c02ccc08300e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 711437337
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330c038033303f3400cd00f373002300c43ff03003030f0000c030300cfc000f1
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 839437337
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4030c30c30c0310f0c0c00c000c03030030c0cc0c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf30c20c0383c0ecf00b3302003c400cdcc00830c2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1031437337
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33030c30ccccc00cf0300333c3000cc33030000c030300f0c03330
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c00d303c40cf1333c4cc3130cc4cccc303300ccc300c400f1
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300eccc0b30c2cf308cccdcc008c0cd30c3400cd033373c02
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300ccc3cce0c0cf330ecf038330e0c33b3033
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 1095437337
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334c0f1033c4ccf130030c031000c03030cc0c000f1
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf330e00ccc33330c03b300e03334cccdcc008330e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1159437337
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30033030030cc0c030c03c30000c03030cc0c33c30
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334ccf100c37030d003c4c0f1300c4cc3130cc40cf1
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0380cc2cf308300e0030830c2cc00b3c02ccc0b30c2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccccc3300ccc333303338cccecf038330eccc380c33
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 1223437337
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380333033cc00f100334c00c000c03030300c73002
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 20487477337
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc3330f0cf03030ccc33f0c
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd33f7cfd33c7cf1ccc40f1c3c40fd
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfcf0e3308c0ef03bf0e
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 71517337
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0f133330c0cc03330c031300303330cccc33030000c0303000cc000cc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3ccf0f330ecc038330e00f0cccfdcc008c0fd333c400fd033f4300e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 135517337
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3003f730020c038c031000c030303003000f1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 199517337
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c00ce0030c000e0c00b30020c038003d300c400f13003000300c0c0000c000c400fd
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 391517337
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300f3030030cc0c030c03c30000c03030cc0c33c30
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc400f1303c40cf1330c4c33103c30cf0c300c4cf31
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b3f02cc30b33c2cc00b3c02330f400fd303f73302
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f30c300f0c33c30fc3b30ce0f03b3c0e0cc3830c3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 455517337
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3103cc40f0c33c30c0310f0c0c00c000c03030030c0cc0c
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f33c20c0383c0ecf00b3f02003c400fdcc00833c2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 519517337
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cf0c300c4cc310f0c0c00c000c03030030c0cc0c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ccf08300e0f0380f02003f73002cf00b3f02
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 583517337
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf3130030cc0c000c030300f0c0cf0c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c00030300c0f03ccf08300ecc00b3c02cfc083c0e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 711517337
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4030c30c3030cc0f0c0c00c000c03030030c0cc0c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf30c20c0383c0ecc00b3c0230cc400f1003f73302
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1031517337
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cc03f300ff03003003cc03cc03f30000c03030cc0c33f30
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c03d33cf400fd30fc40ff1300c400f1033c4cff1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3b30cecf33833cecc008300e333f4c3fd33ff43f0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcc33f3ccfcc3ff30f3cf3cf3cff3830f3cc3cc03f3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1095517337
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc400fd303f4c031000c030303003000f1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc33ce33ff730020c0383fce
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1159517337
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4cf3133c30cc0c03c30c03103cc03c30cf0c33030000c03030030c0c00c
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffdc3ff703fd303f403fd30ff4cc3d003f4cff1033c4c3f1300f700fd
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f383f0e0c0383c0ecc3380fc20ff0b3f02cc00b3c02ccf0b3fc2
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc0ff30cfcf33f333fcf30f300fcf3fce03f38cfce0c3ccc3f3
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1223517337
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf30020c03803f3300c400f1000c030303003000fd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 199397357
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1c0c4c31f0c4c0cf03000c00c3030c030031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003f008c0ef03bc0d000b00df3c400d3034c02
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 391397357
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 519397357
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 583397357
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 1031397357
noncomputable def c289tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500d7ae8ce540026ba0b950017ae8ce54005eba000280cc8640000000060005500068140000663eb20b950009ae8
noncomputable def c289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c82f5ca9017204d72a4b9c8135ca9ce7204d72a73950000d250000000ca0400031f52810000664245400280d0ca9
noncomputable def c289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c289tll c289tlr
noncomputable def c289trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9c80095562a8a0000c08002800050e0172001990b3950000d5dce720bd72a40029af5ca9015403334f4b950006d5d
noncomputable def c289trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x240331f0f2ad0000b9b2ab4001aecc05c80d7556000a663d558b9c8017556ce72005d55b2ad0000483
noncomputable def c289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546703500630) c289trl c289trr
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797927496873) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x35c00b998f019800240030000), (unpackWindows 8 3 5 0xce725ce405ce72a2e5402a80028000), c289t⟩
theorem c289tll_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tll.values = true := by
  decide +kernel
theorem c289tlr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tlr.values = true := by
  decide +kernel
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c289tll c289tlr (by decide +kernel) c289tll_closed c289tlr_closed
theorem c289trl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trl.values = true := by
  decide +kernel
theorem c289trr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289trr.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546703500630) c289trl c289trr (by decide +kernel) c289trl_closed c289trr_closed
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797927496873) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1223397357
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3000ccf0020c03800f3000343031003c4300c000c0c00c300c73002
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 71437357
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 135437357
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 199437357
noncomputable def c293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c293t⟩
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  decide +kernel
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 263437357
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 391437357
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 455437357
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fc02003700d3008c0e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 519437357
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03800030000b30023c0083031003c4300c000c0c00c300c4000d
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 583437357
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0000c000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 711437357
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c300c430310cfc03ff0000c030300c3c0c00c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c038003300ccf30020033403cd03f34f002
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 775437357
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e000cc000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 839437357
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cfc02003700d3008c0e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 903437357
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000ccf0020c0383033000343031003c4300c000c0c00c300c73002
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3300), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 1031437357
noncomputable def c303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30cc0c0f030030c30030300c000c000f0000300c0c
noncomputable def c303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10f0c4033130cc40c31000c4c0310c0c4cc31
noncomputable def c303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c303tll c303tlr
noncomputable def c303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc023c0083c02cf008300200034c00d330373002
noncomputable def c303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f03830ce000cf30c2ccc08f3020c308300e
noncomputable def c303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c303trl c303trr
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c303t⟩
theorem c303tll_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tll.values = true := by
  decide +kernel
theorem c303tlr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tlr.values = true := by
  decide +kernel
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c303tll c303tlr (by decide +kernel) c303tll_closed c303tlr_closed
theorem c303trl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trl.values = true := by
  decide +kernel
theorem c303trr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303trr.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c303trl c303trr (by decide +kernel) c303trl_closed c303trr_closed
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1095437357
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e000cc000dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1159437357
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c000c73c0c330303c0c00c30300ccc030000c000c00330300300c0c
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000d003c4c0f1033c43c31cf0c40c310c0c73031330c4c331
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0800c23f0083302ccc08f0020f0083002030370c0dcc00b3c02
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cf3033303380033300cf3c0e0cc3b300ecc308300e0f03800ce
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 1223437357
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff3000ccf0020c03800f3000343031003c4300c000c0c00c300c73002
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 71517357
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30fc0200f703d3008c0e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 135517357
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30fc0200f703d3008c0e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 199517357
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4c0c00c000cc030031
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc330380c3c30c00ec0f4c02f00b00e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 391517357
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0c00c300c0c330303c0c30030300c000c0033000033300c
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43c31cf0c4c331cc0c40c31000c4c0310c0c4cc31
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc083c02cf008fc020c00b3002033c4003d300f4f002
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c330e0030c30c3cc0383c0e3cc0b30c20c03b3c0e
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 455517357
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f13cc40f10cc703130c73313c3030ccc3300c00c000c3030031
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc33c3bcc230380c3fc0bc023c0b33dc0f433d3008cc2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 519517357
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c4c331300c43031330c4cc0c0f030c00c000c00c300c030c30c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03800c33cc0b30c20c038fc0200c08f002000f73002cf00b3302
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 583517357
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000f43c310c0c4cc3130cc43c0c30c30300c000c0c00c33030c031
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c00c30f03800030300cf302cc308fc023c00b3c02ccc08300e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 711517357
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cc003dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 839517357
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003cc003dcc008f002300c43031000c0c00c0c03000f1
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 1031517357
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0c03f30cc0c0f0300f0c30030300c000c003f0000300c0c
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4cf31003c40ff1330c43c31300c43031030c40f31
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f023fc0b3c023f0083f02cc008f00230ff4cffd0c0083c02
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc3fce003cc33f30c0383c0eccf083fc2cff0833ce
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0x3300), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 1095517357
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff4c03d03fc4003d303f43031003c4300c000c0c00c300c403f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3003cc30f30cfcc30ce0cf38f00233ff730020c0383fce
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 2) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1159517357
noncomputable def c318tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ccc0300c0c33030c00c000c00f3000030300c
noncomputable def c318tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c73031030c4c03103c30cf0c000c43031
noncomputable def c318tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c318tlll c318tllr
noncomputable def c318tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4cff1000f40cf1cf0c4cf31003c4c3f1
noncomputable def c318tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff4c3fd03ff403fd003f700fd303f703fd
noncomputable def c318tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c318tlrl c318tlrr
noncomputable def c318tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c318tll c318tlr
noncomputable def c318trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc08fc020fc083c020c00b30023c00b3c02
noncomputable def c318trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38300e0f0383fc200f0b33c203f0b3fc2
noncomputable def c318trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c318trll c318trlr
noncomputable def c318trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3fce003cc0fce00f38c3ceccf38cfce
noncomputable def c318trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c318trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c318trrl c318trrr
noncomputable def c318tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c318trl c318trr
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 4 3 2 0xcc3300), c318t⟩
theorem c318tlll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlll.values = true := by
  decide +kernel
theorem c318tllr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tllr.values = true := by
  decide +kernel
theorem c318tll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c318tlll c318tllr (by decide +kernel) c318tlll_closed c318tllr_closed
theorem c318tlrl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlrl.values = true := by
  decide +kernel
theorem c318tlrr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlrr.values = true := by
  decide +kernel
theorem c318tlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c318tlrl c318tlrr (by decide +kernel) c318tlrl_closed c318tlrr_closed
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c318tll c318tlr (by decide +kernel) c318tll_closed c318tlr_closed
theorem c318trll_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trll.values = true := by
  decide +kernel
theorem c318trlr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trlr.values = true := by
  decide +kernel
theorem c318trl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c318trll c318trlr (by decide +kernel) c318trll_closed c318trlr_closed
theorem c318trrl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trrl.values = true := by
  decide +kernel
theorem c318trrr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trrr.values = true := by
  decide +kernel
theorem c318trr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c318trrl c318trrr (by decide +kernel) c318trrl_closed c318trrr_closed
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c318trl c318trr (by decide +kernel) c318trl_closed c318trr_closed
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1223517357
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc300ecc008f002003cc3031003c4300c000c0c00c300c4003d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 7365377
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e000083002cc008c031000c0000c3003000f1
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 71365397
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f003300fc0e3008c0e000ccf103c70f1c030030c0c000cc0c7cf1
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 135365397
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f03103c700c00c000c00c70f1
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 199373397
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40cd03c70f133c400cc030c3000c3030f0c3031
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc0e000f003c008c023337ccd0008c0e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 199381397
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf100370f1c0c40f133c400cc030c3000c3030f0c0031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003303bc0ec00c002c008ccd03370cdf334c02
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 199389397
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103370f1c0c40f133c400cc030c3000c3030f0c0031
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003303bc0ec00cc0200380023337ccdc00b00e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 199413397
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43330cccc33030000c0303000cc0c00c
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003cc00f300e0cc3b330e3000b3002303340ccd33334300e
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 199421397
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c400cd00cc4c031330c4c33100c30c00c330300c30000c030300f0c0c30c
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc030f00c3c0ecc308300e0c00cc302ccc0b3c02cc008cc0200c0830c2
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 199429397
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c400cd300c4cc3130cc4c00c330300c30000c030300f0c0c30c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30030f00f30c20c0383c0e00c08c302cc008cc02cf00b3302
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 199437397
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd033c400f1303c4ccf1300303330cccc33030000c0303000cc0c031
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00c330eccc3b30030c0380cc23330800c23000b30023030b300e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 199469397
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40fd03c70f133c400cc030c3000c3030f0c3031
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fc0e000f003c008c0233f7cfd0008c0e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 199493397
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4c00c300c400f10cfc00ff0000c0303000fc03ff0
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c300e0cf383fce33ff4c002303f4c3fd03ff73002
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 199501397
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c03303103c7c3000c303030c000c
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4ff1f3c43f1cfc7ff1
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e000b0023008ffdf3f43fdcff7ffd
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300ffce333bcce3f38003
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 199509397
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33c30030c30030cc0c30c303c30cf0c33030000c03030030c00f30
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4c002300f4cc3d003f4c0f1033c4cf31330c4c331003c4c3f1
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0833c2cfc0830c2cc30b330203c0803023300b3c0230c08cf02
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f3c030c00f30030300c330e0fc383c0e0c03b300ecf03b30ce
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 199517397
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x800f1000f400fd300300031000c0303000030c031
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30000c30030030c300e0c00b30020003800ce
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 263365397
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cc023038003c0c40f100c000cc0330f1
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 391365397
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000cc031000c0000c3003000f1
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 455373397
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4000d
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 455381397
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 455389397
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030000b30020c03800f1000c0c00c300c4000d
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 455397397
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 455413397
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4000d
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 455421397
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 455429397
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30030000b30020c03800f1000c0c00c300c4000d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 455437397
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4000d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 455469397
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c038c031003c4c00c000c0000c000c4003d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 455477397
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4003d
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 455493397
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4003d300c400f100fc40ff00ffc030f0000c000f00cfc0c00c
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0c00c300e0c33833ce03ff4cffd303f403fd30ff73002
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 455501397
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0c00c300c4003d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 455509397
noncomputable def c349tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4030c30c30c00c000c0033000030cc0c
noncomputable def c349tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008003d300f4c0f1330c4c331003c40cf1
noncomputable def c349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c349tll c349tlr
noncomputable def c349trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b30c20c03800c20f00b3c02ccc0830c2
noncomputable def c349trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00c0c030f00c3003cf038330e0000f3003
noncomputable def c349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c349trl c349trr
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c349t⟩
theorem c349tll_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tll.values = true := by
  decide +kernel
theorem c349tlr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tlr.values = true := by
  decide +kernel
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c349tll c349tlr (by decide +kernel) c349tll_closed c349tlr_closed
theorem c349trl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trl.values = true := by
  decide +kernel
theorem c349trr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349trr.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c349trl c349trr (by decide +kernel) c349trl_closed c349trr_closed
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 455517397
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1000f40331300c4cc3130cc4030c30c30c00c000c0000c330300031
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c030030c30030f03800030300c30c2cc30b3c02cc0083c02ccc08300e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 519365397
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c000e0c00b30020c038c031003c4c00c000c0000c000c40002
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4423365397
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc008300e0c00c00f1000c0c00c300c40002
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8263365397
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300e0c00c00f1000c0c00c300c73002
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 9543365397
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc03003c003300bc02303b003
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 10823365397
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc008300e0c00c00f1000c0c00c300c40002
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 22343365397
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc300e0c00c00f1000c0c00c300c73002
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 23623365397
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33302cc00b3c02303c4c331003c40cf1300c4030c30c30c00c000c0033033030cc31
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03fcf00c003f0300c3003cc00c3c030cc383c0ecf038300e0c30b30c2cc0380003
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 711373397
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0ccc02c334ccd303b0f1c0c40f1003003030c3c30c0300cd
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 711381397
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c400c00c0c30f0c300c
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038033c0ccccdc0340cdc334c02
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 711389397
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c400c00c0c30f0c300c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333038033c0cc00ec334ccd300b00e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 711413397
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c430cd303c4c031003c40cf100c30f330300300330000c0f0300ccc0c30c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33cf0cf3033ccc383033030cc300ecc03b3ccd033343ccdcc008330e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c362M : Machine 4 := unpackMachine4 711421397
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c0ccc0f330300303c30000c030303c0c0fc30
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4033130cc40c3100c30c30c300c4cc31
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c2cf0083302ccc083ccd0033430cd033373002
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc3c0e0f30b3cc20c0380033
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 711429397
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c038030e300c400f1000c0f0303003030cd
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 711469397
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c400c00c0c30f0c300c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e33f7cfd300bc0e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 711493397
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc403cc300c400f103fc03ff0000c0f0300cfc0c00c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc33ce0ff38303333ff730020c3f4c3fd03ff4300e
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 711501397
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c400c00c0c30f0c300c
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4ff1f3c43f1cfc7ff1
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c366tll c366tlr
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cffcef338fce00cfc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 711509397
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c33c30030c3fcc0c00c30c300f300fcc03330000c0f0303ccc33f30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd033f700fd33cf400fd0c3f4c3f1300f40cf1003c4c0f1333c4c33d
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c20c038c3c2cf30803c20cf0830c2cc30b3cfd333f43cfdcc0083cc2
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33cf0cf303330f383033030cf30cecf3383f0e0cc3b330ecfc3803ce
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199933) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199933) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8455365397
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c4c0310c0c4300c000c0000c30030f00c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30330003c300ecc008f002fc0080033
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 11015365397
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0310c0c4f0310c030f00c000c0000c300300031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00330c0cc000ffc008000e0c00b30023c008300e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4679365397
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003f30023c008300e300c400f1000c0c00c0c0300002
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8519365397
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 9799365397
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c703130c4c0c00c000cc030031
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33003c033300bc02303b033
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 11079365397
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330003f30023c008300e300c400f1000c0c00c0c0300002
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 22599365397
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23879365397
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0300c0c330303c0c30030300c000c0033000033300c
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0080cf10c00b300230cc400f130c30c031330c4c0f1
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03830c2cc308300eccc08f302cf008fc020cc0800c2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc3c33cf0cc003f0c0cf3033cf038330e000cc0c33
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 25159365397
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fcf0020c0383033300c400f1000c0c00c0c0333002
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 903365397
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333038033c0cc0f1c3c700c00c000cc0c4c02
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1031373397
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c403f1300c40ccc3333000f1003330cf03003300f0000c30030033c0c0cc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0cf3cce0c0cc0333cc33b300e0c33b300230034c30d0c0383cce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1031381397
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x53206907d03c5cc81a41f40f000177d065d3080f88001a40f122a06907d03c00000641f405000127d0655280000000000c0000007d024300005300006405000057d065d30
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x122a06907cf4114c81a41f3d0522a01907cf4114c80641f3d0573201907cf410053107d0809603e200018f41000000003140400004090c50100001065d485603e200068f41
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1425929143553) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x177d064c563e23c000069a8000500000c0e00015f4093038f88f00001a1a0173107d0819400127d064a750000106555d2400004197525d0122907d08194530500000602
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x3203c06907e2c014c41f419830173107d0660ca80f01a41f8b0000107d0240c000500641f333203c019089f8a80f01a4227e3203c069089f8048a41f41983
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184782384538238) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408058014977857) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x6907c641f00069f41941f40069000641f409000180000), (unpackWindows 13 3 6 0x203e25cc80532048a80001700048c80f2a03c05cc00530048a000140000), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1425929143553) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184782384538238) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408058014977857) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1031413397
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33030c30ccccc00cf0300333c3000cc33030000c030300f0c03330
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4c00d303c40cf1333c4cc3130cc4cccc303300ccc300c400f1
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300eccc0b30c2cf308cccdcc008c0cd30c3400cd033373c02
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330f0cf3c3300ccc3cce0c0cf330ecf038330e0c33b3033
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1031429397
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0d00fc4c00d30cc4c031330c400f130c30c00c330300cf0000c000f00003000cc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330c0cc3c330f3383c0e0c3380033cf30b3302cc3083c020c00b3002cf008300e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1031437397
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d3303400f1330c4c33100fc4c30c00330c00c000c00cf033030c031
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330c3383cce0c0cf3cc20c03b3302cc00b3c02cc3083c0e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1031469397
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d330f400f1330c4c33100fc4c30c00330c00c000c00cf033030c031
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330c3383cce0c0cf3cc20c03b3302cc00b3c02cc3083c0e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1031477397
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d30cf400f133f30c03100fc4c0cc03330c00c000c00cf000330c3cc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f3cffcf30f30cccc3f33cf3cc3033cc0cc30cecc008300e0f3380333
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1031493397
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4c03d003c400cc300c403f10ffc033f003fc00cf0000c030f00f3c0c00c
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc03330cf3830ce0f3383fcecc0080ffd33ff403fd303f4ccfd30ff4300e
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1031509397
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3d00fc4c03d30cc4c031330c400f130c30cc0c00c300cf0000c000f03003000cc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333030cc3c330f3383c0e0c3383033cf30b30c20f30b3302cc00b3c020c308300e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1031517397
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf400f100fc4c03d0033003cc000c00cf030030c031
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf300ccc0f330c3cc3ccecc008300e0c3383033
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1095373397
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c703100c000cc0300f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e3337ccd300bc0e
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1095381397
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf100c703100c000cc0300f1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333008c0ec334ccdf337c0e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1095389397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf100c703100c000cc0300f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c038c0ef334c02003bc0e
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1095413397
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf1cccc0c00c000c003300ccc0c031
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cc330eccc383033cc008300e303340ccd33337300e
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 1095421397
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3100cc4c33100c30c30c000c0c00c33030c031
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc3c0e0c0cc0c330c30b30c2cc00b3c02ccc08300e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1095429397
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc0c000c00c3030030c30c
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c330c0383c0e0c0cf3302cc00b3c0200c0b30c2
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1095437397
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334ccf100334c0cd003c4c0f1000c0c00c300c40cf1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc33330cc3b330ecc008300ecc0383033
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1095469397
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1f3c703100c000cc0300f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc0e33f7cfd300bc0e
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1095493397
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff130030c031003c40ff0000c003f00cfc03ff0
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c03833ce0ff38cffd303f4c3fd03ff73002
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1095501397
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7ff1cfc4ff1c0f7cf1c3c4cf1c0c4030003300c03c43f1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33ff3bcce3f38033f038c023038ffd0ff73fdfff4cce
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1095509397
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c40f0c33c30c03133030030c000c00f3030030c30c
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300f4cc3d003f40cf133cc400f1303c4c3f1
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03833c2ccf08300e0c30b30c2cf00b3302cfc0803c2
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c33cc0cc0c330f0cf30cecf038330e0fc383033
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1095517397
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd003f4c0fd30ff400f1000c0c00c300c40ff1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff300fcc33f303fcc3fcecc008300e0cf383033
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 1159373397
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4000d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 1159381397
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3140400006600c50129b98001c38d0a4a400070e3421b98001c38d0014a0000050101290001c38d0000539981f280005ce6607ca0014a00018e140000000000c0000003998030000040e660548084a400070e34
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x120063a48d40848070e9234014a70e65b8100040e66021f4040870e65b8101729c3996e04a6e600070d390000198155d04a4a400070d3901290000634e484a400070d3921b98001c34e400006607d05d
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1711788053) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1021b01c3a66614a6c070e999805ca70e6604a01021c3998128014a70e6604a0005ce6602958000018e8d2164a43400007068000500000a0e5ca48070e923452850000060200014e6602838000070e6604a
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x529b01c3a39b5ca6c070e8e6d729201c3999340848070e664c529201c399934086c070e8e6db98d00001c7200014018e8cac05ca70e8d26e01021c3a349b8014a70e8d26e4a434000071c8001201c39993
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407485051807334) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90787048301709) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xe66000071c39901c38018e000180000), (unpackWindows 19 3 6 0xa6e621b98a4a42129004a45ca6c529b4086c00175ca4852924084800120004005ca005280408000140000), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1711788053) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407485051807334) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90787048301709) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 1159389397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03800ce003c4000d000c0c00c300c40002
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 1159397397
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb854a0513e000664c01500000a040000003281015065c2ae0b741970ab8000000006000540006614000065c2ae2f741970ab8
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba1c0333596f7400cb9c1001c0333594a8700ccd65bdeeb856e8405400cb9c1000ab856e8405bae15ba12deeb856e84b7400cb9c1
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1184874105241) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16e65c1158b74199974ebdd06665d3800299704562a26001b8bae898006e2e9f260000c08002800040e00006665c58054199974e
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e8980cccf303b400196cd0ed00065b32a2603333cee8700cb86abdee65c115800700cb86a2a1c032e1a800280ccca3
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789092697174) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595138) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19700198032c0030000), (unpackWindows 14 3 5 0x113e5ef72dee02dee899513ba1c54380075ee82dd002a00028000), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1184874105241) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789092697174) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595138) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1159413397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4000d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1159421397
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xdc003400f1303c40cf1300300031000c0033000030c031
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccc0ce000cc3033cc038330ecc00800c20c03800ce
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1159429397
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03800ce003c4000d000c0c00c300c40002
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1159437397
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130c30c031330c4cc0c000c0033030030030c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf00b0c0dcc00b000d303c40cf1000340c0d
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc383c0ecf038300e0030830c2cc30b300e
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0c330f0cc3033303380033300cf3033
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1159469397
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a0000050114a49860e51f052927583947c00048018e51f0a5e07586103429781475840d052921983947c29780661840d0000051d6901429780019840d0000051d183000000000000c000000409183000052800064050a5e061861034
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a49d6107dd452850000060214a4866107dd4a5e075838d510004801907dd4529261841f7529780660e3544a5e051d68d4129780018e3544014a69025719000009183140400007460c50100528e51d5c64a5e061838d51
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa49f00660e425e035475860e8049f00018e425e035861860e9780d0066183a5e034661860e9780d7586183a00014e51d68a800001907521614a5dd6908098000540918a0e00000e51d1808000500000a0e0001547462839780d0001983a
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a5d8610760c529775841d83005298394752c000500641d2b000006394752c529719841d8314a5d839481d9780d3947586a14a5c639481d8a49f51d60e422927d86183908a49f75860e4200529841d4978000075a40903
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181003234971202) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1761756674) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0xe51d51d69475875861861819860019860e50639475a41d61061840661000641d60e61838660e00639a40951d190246000180000), (unpackWindows 7 3 6 0xa5e014a5c529200048014a000140000), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181003234971202) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1761756674) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1159477397
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4003d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1159493397
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4003d300c400f100fc40ff00ffc030f0000c000f00cfc0c00c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3830330033830ce0cf38cffdcc008c3fd303f403fd03ff4300e
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1159501397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033cc008300e0033800f1000c0c00c300c4003d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1159509397
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c33133c30c30c03c30c031330300f30300303330000c00330cccc0030c
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd30cf70c3d330f4cf3d300f4003dc00f4ccf1303c40cf130fc40c3d
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03b300e0cf0b3cc200f0b33c2cc308c0c20c30b3f02cf00b3302003083cc2
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3c33cc0cf3cce0c0cc0c333033b3f0e0033b330ecf038330e0fc3b30ce
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1159517397
noncomputable def c413tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130c300f0c33c30c00c000c0033003cc0cc0c
noncomputable def c413tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d30fc4cff1000f4c0f130cc4cf31003c40cf1
noncomputable def c413tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c413tlll c413tllr
noncomputable def c413tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd303f403fdc0ff400fd030f70c3d330f700fd
noncomputable def c413tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b3f020030b3c02c3ff4cffdcc00b3302
noncomputable def c413tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c413tlrl c413tlrr
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c413tll c413tlr
noncomputable def c413trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0e0c03b300e0f0383fc20cf0b33c203f0b3fc2
noncomputable def c413trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f38c3ceccf3b30ce0fc3800ce3033803ce
noncomputable def c413trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c413trll c413trlr
noncomputable def c413trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cf0cc00f3303cc0c33cff383033cc0cc3c33
noncomputable def c413trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcccff30ffcf33f300fccc3f30cfcc0ff3
noncomputable def c413trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c413trrl c413trrr
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c413t⟩
theorem c413tlll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlll.values = true := by
  decide +kernel
theorem c413tllr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tllr.values = true := by
  decide +kernel
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c413tlll c413tllr (by decide +kernel) c413tlll_closed c413tllr_closed
theorem c413tlrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrl.values = true := by
  decide +kernel
theorem c413tlrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlrr.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c413tlrl c413tlrr (by decide +kernel) c413tlrl_closed c413tlrr_closed
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trll.values = true := by
  decide +kernel
theorem c413trlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trlr.values = true := by
  decide +kernel
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c413trll c413trlr (by decide +kernel) c413trll_closed c413trlr_closed
theorem c413trrl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrl.values = true := by
  decide +kernel
theorem c413trrr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trrr.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c413trrl c413trrr (by decide +kernel) c413trrl_closed c413trrr_closed
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 5063365397
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03f303fcc30330c0380033003cf3002003c43002000c4003000030c00c300c4000e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 10183365397
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00b3c0200cc4c331003c4c30c300c4cc0c000c0c00c00c30cc31
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30033c3c33003cc03f30f03830330c30b30c20c0380c33
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0ccc00), (unpackWindows 3 3 2 0x3300), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 11463365397
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc0c000c00c3030030c30c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f03830330f0cf30c2cf0080302ccc08300e
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 17863365397
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc300e0c0cc00f1000c0c00c300c73002
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23047397437
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c73330300f00330000c330300ccc0c031
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff033f0cc3b330ec00fcccc20c038c0c23333730020330b300e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 71437437
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f133c40f1c3c7cf1c0f30f000f0c3000c303003c3031
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0cc03f00f3033338c0ef03b0cdc0340cd300bcce
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 135437437
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03303b0cd3008303c3c703103c403c00c0c30c0f00cd
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 199437437
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd033340cf1003c4c0f1333c73330300f00330000c330300ccc0c031
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f33030cc3b330e00c0cccc20c038c0c2cc00800c20330b300e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 2) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 391437437
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c03f30cfcc330f0cf0c03330000c33030030c33330
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33133cf0c031330c4cc3ccffc0c03c030f0c33c
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330233f373002cf008cccd003c4c0cd03334c3cd
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f030f03803030cc0f3fc2cc30b3cc2ccf08300e
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 455437437
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c333f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc4cf31300c40c31330c4c33c33cf00c3c000f0c03c330f00031
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00833020c00b30020f008cccd30f34c0cd0303400cd03334cfcd
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f030f038000300c0f33c2cff0b30c20fc0b3f02cf308300e
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 519437437
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc03ff00f3c33cf00cfc33f300c3c33c30000c33030cccc330f0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc4cf31330c4033130cc40f3c33cf0033c300f0cc3c30cf0c031
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0830c20300b3c02ccc080fcd33f3403cd30334cccd30f373002
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f03030383c0e0cc0c3fc2cff0833c20f30b3cc2ccf08300e
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 775437437
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c0c3000f3031
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc0ec334c023038333
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 1095437437
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd303c40cf1333c4c031000c33030300f000f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333ccc3803330cccf300e3333730020c038330e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c427M : Machine 4 := unpackMachine4 1159437437
noncomputable def c427tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c030f0cc3c03cf000cc33330000c33030cf0c33f30
noncomputable def c427tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031330c4c33100cf0c33ccffc0c03c330f0cf3c
noncomputable def c427tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c427tlll c427tllr
noncomputable def c427tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3037000d300340c0d30fc4cff1303c40cf1333c4000d
noncomputable def c427tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd33c34c0cd333340f0d00c37030d30c370f0d
noncomputable def c427tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c427tlrl c427tlrr
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c427tll c427tlr
noncomputable def c427trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30830c2cc3080cc2ccc0b3f0233f373002cf00800c2
noncomputable def c427trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e0cc3b330e0fc383c0ecff08300ecc03b3c0e
noncomputable def c427trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c427trll c427trlr
noncomputable def c427trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf3fce000ccc0333333b3cce3033b30ce0333b33ce
noncomputable def c427trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33ccccc0f330fccf3c33030cccc330f0cc3333
noncomputable def c427trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c427trrl c427trrr
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c427t⟩
theorem c427tlll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlll.values = true := by
  decide +kernel
theorem c427tllr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tllr.values = true := by
  decide +kernel
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c427tlll c427tllr (by decide +kernel) c427tlll_closed c427tllr_closed
theorem c427tlrl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlrl.values = true := by
  decide +kernel
theorem c427tlrr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlrr.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c427tlrl c427tlrr (by decide +kernel) c427tlrl_closed c427tlrr_closed
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trll.values = true := by
  decide +kernel
theorem c427trlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trlr.values = true := by
  decide +kernel
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c427trll c427trlr (by decide +kernel) c427trll_closed c427trlr_closed
theorem c427trrl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trrl.values = true := by
  decide +kernel
theorem c427trrr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trrr.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c427trrl c427trrr (by decide +kernel) c427trrl_closed c427trrr_closed
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 135517437
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30083c3c3c703103c403c00c0c30c0f00fd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 199517437
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403dc0f003100c0c3000f3031
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3033b0ce300800e30380c3
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 391517437
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00cfc333f00ffc030f0000c3303003cc330f0
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc4cf3c00cf0c33c03cf0c031
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecc008300e0fc380ffd303f403fd30ff4cffd
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 455517437
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31003c4c03100cf00f3c00cc433f00ffc030f0000c330300f3c0c03c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc30ff08300e0330c30c20f3080ffd303f403fdcc00833c2
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 519517437
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c30c33830c300c3b30020c0380f0e300f400f100fc4c03c000c33030300c4c0fd
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 839517437
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdc0f303100c0c3000f00f1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f338cf3303bc0e333bcf3
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1095517437
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff40ff1303f4c031000c33030300f000f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730020c0383fce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1159517437
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1300f00f3c33cf333f00ffc00f30000c330300cfc33ff0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffdc3ff403fdc0ff4c3fd003f700fd30fc4cff1300f4c0fd
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce03f3b30ce00f38c3cecff08300ecc0080fc20ff083f0e
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f3cff3830f3cc3cc33f3
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 199437497
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd033c400f1303c4ccf1300f03330cccc33030000c0303000cc0c031
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f3303cc00c330eccc3803030c0380cc23330800c23000b30023030b300e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 199493497
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f10ffc33ff0300f033f0ccfc33030000c0303000fc00ff0
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcecc00f30020c03833ce03ff4cffd003f4c0fd30ff4c002
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 199517497
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c403dc0f003100c0c3000f3031
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c3033b0ce300800e3038c03
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 455437497
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f30030c0383002cc008000300034c031003c4c03c000c0003c000c4c00d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 455493497
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c031003c40ff103fc03ff0000c030f00cfc0c03c
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030c03833ce0ff38cffd00ff4c3fd03ff73002
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 455517497
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf30c30c30330c300e0c3083cc2cc00c033d003c4c03d300c40030300f0033c00cc73002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4423365497
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003cc0e0008c02f038cf103c70f1c0f0030c0c003cc0c7cf1
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 10823365497
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c3003cc008300ecc00c00f100008c03c000c0003c300c43002
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 22343365497
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff038c023038c0333c40f1c3c703c00c003cc0c7cf1
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23623365497
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2cc0080cf1333c430c2003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cff3cc3cc30c3cc3300ff330ecc00f300ecf308300e0cc3830c3
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 711413497
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c733c3cf3f3cc0f3c3c00c3c3000f033c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc02c3c4ccdf334c0e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 711421497
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada80038e0036a01c63800dac6388a8036b88e22a00028f126dc00018549a500004712694000000006010da800018001500019a500da8e388a8
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15001e14d4000614e28100011c29c540028f0aba101500000a040000003281036b18c63800dae2318e0036b1c46380000470a281
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58668030176) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001038006e231c55001b1c47154a828000302015a01c71540068e31c55000118e14d400062385352a1a000f154006c631c55
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b88e2b2c0568078acb001a38e2b2c006c638acb000b1c2a4e8a868000a9b000a38e24a8002c63892a000b88e24a8006c70aacb
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562338090) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685999413) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47118e071c00788e2388c63188e3100e31c280018000), (unpackWindows 6 3 5 0xa8680ad001a02a00028000), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58668030176) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562338090) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685999413) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 711429497
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e30ccc0e3334c020c3b03103c403c00c3c30c0f30f1
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 711501497
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c403c00c3c30c0f0cf1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c33f33bc0e3338fce3008ffdfff43fd33f7cfdcff4c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1095437497
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4ccf13033400f1000c0c03c300c4c0f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cc0cc03330cccc330ecc008300ecc03b330e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1095493497
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c43ff0000c033f003fc0c03c
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1095517497
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff400f1000c0c03c300c40ff1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3b3033
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1159397497
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c4c03cf00f0c330000c00330c0cc3c330
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c453tll c453tlr
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cfc0ce000cff30eccc38f30e3033b300ec0308300ecc008fcf1ff3c7000d00308330e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1159437497
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c4033c000c00330300f0c33c
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b30020c3080ccdc003400cdc03370ccd
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3b330e3033b300e0f30b3cc20c038330e
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cf30f30f3ccc333300cf303300ccc30f3
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1159517497
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03d033c4c3f133fc4cf3c300c4c03c000c00f3003cf000f1
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c2ccf0b0ffd33ff73002c0ff4c3fdc03f4c0fd00ff40ffd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3b3fce30f3b33ce03f38c0cecc338300e0ff0b3fc20fc3803ce
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f3303cc30f3cc3cc33f3
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 11463365497
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4cf3c300c4cc31030f0cc3c000c00c30300f0c33c
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c2ccc083f02cfc080302003c73002cf0083302
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33cf0cc3333ccccc3c0eccf0b3fc20c03b3033
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf0333ccccf30f3f3ff3cc3cf3cf3ccfccc0cf
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 7687397537
noncomputable def c457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc300f0c0cc30f30c33c30fc0c330303c0c3c030000c0c0300c0c00c30
noncomputable def c457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c3f0f0cc3c0f0f00f3c0f330fccc0333030cc3c330cccc030f0
noncomputable def c457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 816) c457tlll c457tllr
noncomputable def c457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c331003c7cc31f00c4cc3130cc4c33cf0cf0cc3c300f3c03cf30f0c031
noncomputable def c457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1003373cf1f33c43cf13f3c7f0f1033c730f1f03c430f13c3c4ccf1
noncomputable def c457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c457tlrl c457tlrr
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c457tll c457tlr
noncomputable def c457trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cd3f3343ccdcf337fccd33337f0cd0333730cdf033430cd3c337cccd
noncomputable def c457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc038300ecc30b3cc2cc03b3002cf008f3cd0cf3733cdfcf373302
noncomputable def c457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c457trll c457trlr
noncomputable def c457trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fc303cc00f0003f000ff003f330e3cc3bfc0ecf038fc0e0cc3bf30e
noncomputable def c457trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccff333c0ccf3033fc0cfc333fc30f0033f030ff303c030f30c3f00cf
noncomputable def c457trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c457trrl c457trrr
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c457t⟩
theorem c457tlll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlll.values = true := by
  decide +kernel
theorem c457tllr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tllr.values = true := by
  decide +kernel
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 816) c457tlll c457tllr (by decide +kernel) c457tlll_closed c457tllr_closed
theorem c457tlrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrl.values = true := by
  decide +kernel
theorem c457tlrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrr.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c457tlrl c457tlrr (by decide +kernel) c457tlrl_closed c457tlrr_closed
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trll.values = true := by
  decide +kernel
theorem c457trlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trlr.values = true := by
  decide +kernel
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c457trll c457trlr (by decide +kernel) c457trll_closed c457trlr_closed
theorem c457trrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrl.values = true := by
  decide +kernel
theorem c457trrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrr.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c457trrl c457trrr (by decide +kernel) c457trrl_closed c457trrr_closed
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 10247397537
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc331003c4c33c300c4cc310f3c0c03c000c00c300c3c0cc3c
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c300e0f03800cfccc0b30c2cc00b3c0200c0b3cc2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14087397537
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0c0fc0c3f0f0fc0f0f0fc3c030f0000c03030cc3c003f0
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03cf00f33ff03ffc3fff033fc3cff0fcfc00ff0c3fc03ff0
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff033fc00ff303fc30ff3c0fc0c3f300fccc0f000fc303f330fc
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1c3fc4c031003c700f1f3ff03ffc03ff30ffc33ff33ffc
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd30337c0cd00f37fff1003373ff1f3fc43ff13ffc700cd
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcd3ff34cfcdf3f343fcdfcf340fcd0cf3733cd3cf370fcd
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcff38ffcefff38f3cefcf3833cecc008300eccf383fce
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc3ff03fff0fff00fff03ffc03fcc0fff03fcc3ff
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 16647397537
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3730020c038c031000c030f0300f000f1
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 135437537
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300303c0c300e00f3730020c33800f100fc4c03c000c030f0300c4c00d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 199437537
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0c03c330f03cf0cfcc030f0cc3c33cf0
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1303c40cf1333c4cf31300c4cc3130cc400f1
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340ccd3333400cd33034c30d33c34c0cd
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2ccc08cf02cfc0b3c023000b300233008c302
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3c2ccf0b3cc2cc3080cc23330803c2
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cfc3b30cecf33b330e0f03b3c0e0cc383f0e
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c33030f00f3c0300c0f3303
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 391437537
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc31330f0cf3c300c43cf0000c00c300c3c0c03c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ccf08300e0f03b3c02003c403cdcc00b3f02
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 455437537
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c300f00c3c330f03cf0000c000f00c3c0003c
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003403f100034cf31300c40c31330c400f1
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0b3c020fc0b300233c3403cd0c0083c02
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c30030f00c3cce0c0383c0e0c3380003
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 519437537
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3133cf0c031330c4c03c000c030f00f3c0cc3c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ccf08300e0f03b3c0200f3730020300b3f02
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 583437537
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf31300f0cc3c000c030f00f3c0cf3c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030f03800030300f33c2cc00b3c02cfc08300e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 711437537
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0380f3300f340fcdcc008c03c300c433f0000c030f00ffc000f1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 839437537
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c33cf0c33c330f03c3c0ccf003f0300f00cf0000c030f00f3c0303c
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c34cf0d03fc4c00d33034cf31003c4cc31033f0c03130cc403f1
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc308f0c23cc0b3f023fc0b3c023f00b30023333403cd3c00b3302
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330cf3830330f0cc3c0e0c33b33c23f30833c20c0383cce
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1031437537
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc3c30cf0cf3c0f3c003f0000c030f0033c0c03c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d00fc40ff130034cf31300c4cc3130cc400f1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30b3302cfc0b30c200f37300233c34c0cd333373c02
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c0cc3c330cccc3cce0c0383c0e0c33833ce
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1095437537
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33133cc4c03130cf0cf3c330c73cf0300f330f0000c030f00f3c0cc3c
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd00f34c0cd33c3400cd03334c00d33034ccf1303c40cf130fc4c30d
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330eccc383c0e0c03b300ecf03b30c2cf30b3302cc00b3c02cfc0b33c2
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303ccf30330f0cf3ccecfc3b30ce0c0cf3c33
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1159437537
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3c0f3c33cf0300f330f0000c003300c3c00cf0
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4cf31003c4cc3130cf0cf3c300c4c331
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3034c00d03034000d333c403f130fc7000d
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cf0d00f340f0d00c37030d30c370f0d
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cc3080cc2cf30800c2cf00b3302cfc0830c2
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3383f0ecfc38330ecc0383c0ecf03b330e
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cf3cce000ccccce0c33b30ce033383cce
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc3c33cc0cc0c33330cf3c33
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1223437537
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380f33033cc00f100f34c03c000c030f0300c73002
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1287477537
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ff730020c038c031000c030f0300f000f1
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 10247477537
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f30020c038030e300c400f1000c030f0300f003fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14087477537
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f330fccffc0c03c3c0f330f003fc3f030000c0f0300c3c03ff0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc300c4cffc0fff33ffcccff0f3fc00ff0c3fc0cff00ffc
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc00803fd30ff40ffdcc3f4f0fd03fc4c0fd0c3f7f0fd
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff30ff0cfff33ff3c0fff03f0cf383fcecc0fc30ff
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16647477537
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4c031f00c400f1fc3c0c03c000c030f03c3c3c03c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc03830ff3c3fc300e3cff7f3fdcc008f00e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 20487477537
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003c40ff133ff0c3fc03ff0c031303f03ff0300f033f0000c030f003fc003fc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff0ff38300e0cf38cffd30ff40ffdcc00b303f
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 21767477537
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff730020c038c031000c030f0300f000f1
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 71517537
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff0c3fc33ff03ff0300f033f0000c030f003fc0c0fc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc30cf383fce0cf0ccffdcc008c3fd303f403fd03ff4300e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 135517537
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc300ff730020c038c031000c030f0300f000f1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 199517537
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000281ef7403473435aa00068dceea8001a3711ad00d1cd0000000006000560006894000a03472c35dd00d1cd0
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ae9a39ee946a80019f1408a00d15e5023468e7ba75d600067c5000068e66575aa0000b99eea80002e67bd600067c5
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x41a39a4e46b4001a8fb5dd0006a3eef74001a8f8002800060eef7a68e7ba4ac28000302d52e0000c0808d00d1a2e
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x234033f54fbde80cfd33001068af54d1ae80cfd33d77a034599bbde80d166600011ccd00f5de80cfd33
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1215073949286) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3701886656233) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347203440030000), (unpackWindows 13 3 5 0x77bdd77a8d77bdd6bba46b4046bbaa6b54015800200028000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1215073949286) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3701886656233) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 391517537
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0cf3c300f0033c30cf00cf00f3c030f0000c00f30cc3c33cf0
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd300f4c33d33cf403f130fc40cf1003c4c0f1333c4cff1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3383cce0fc3b3f0e0c33b300e0cc3b300230ff4cffd0c03b330e
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c33c3ccf0c0fc3cc30c3cc3ccf3b3fce0c30f3cc3
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 455517537
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d00fc40f31003c4c03d300c4033c03cf00cf0000c030f0300f00331
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc303f0c30c30c3383cce0330c33c20ff0830c200ff730020f308300e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 519517537
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cf3c300c4cc310f3c0c03c000c00c300c3c0cc3c
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f3fc20c0383c0e03c0b3f0200ff73002cf00b33c2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c485M : Machine 4 := unpackMachine4 583517537
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100ff4c031330c4cf31300f0cc3c000c030f00f3c0cf3c
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f03cff08300ecf00b3f02ccf083c0e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 711517537
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f103ff03ffc3fff0f0fc0cff00ff0000c030f0300f0f3fc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc33ce0ff3833f333ff73002303f403fd30ff4300e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1031517537
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc4c03c000c030f003fc00ffc
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc300e30ff4cffdcc00833ce
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1095517537
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd03fc4c0fd00ff4c031000c030f0300f000f1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730020c0383fce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1159517537
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c403f1300c40f3c33cf000f1cf3c00cf00f3c030f0000c00f30cc3c0c03c
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff70ffdc0ff4ccfd00ff4c3fd033f700fd303f4cf3d33fc4c03d003f70cfd
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf380fce00f383ccecf338c3ce0c338300e0fc383fc2cc0080fc2cff0b30ce
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcc0ff30cfcf33f333fcf3cf300fcf30f3cff3830f30f3ccc3f3
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1223517537
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ff730020c038c031000c030f0300f000f1
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 7365557
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038cf1f3c4c02c0c40f100c003cc0f30f1
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 7365577
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330e0c03b300e0cc383cc20c30b30c20330b3cc2
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 71365597
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc0230380c3c0c40f100c003cc0f30f1
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 135373597
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec034c02030c0f1c3c703c00c003cc0c400d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 135381597
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303b00d30080c3c3c703103c703c00c003c00c400d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 135389597
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330cc0ec034002300bc0e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 135397597
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3303b00d3008003c3c703103c703c00c003c00c400d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 135413597
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43330cccc33030000c0303000cc0c03c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c3cc30f300e0cc3b330e33337300200334c0cd03334300e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 135429597
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c30f30020000830020c03800f100034c03c000c0003c300c4c00d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 135437597
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c003cc0f3031
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033008c0e000cc03
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 135469597
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 135477597
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3300cc0230380c300f40f1c3c703c00c003cc0c703d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 135493597
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c031003c40ff103fc03ff0000c030f00cfc0c03c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c30c03833ce0ff38cffd00ff4c3fd03ff73002
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 135501597
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 135509597
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf73002300f40cf1333c4033d003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc2cc3080cc2cf308330e
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 135517597
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 199365597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303800ec0380c3c3c703103c703c00c003c00c4c02
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 2823365597
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc30cc0e030ccc3c3c703103c703c00c003c00c4c02
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 4103365597
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f330fcc3003c0c33008c0ef03b0c3
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 9223365597
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30080f1c3c733130c43313cc4031ccf0f3c30f003000f303c0cf3031
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfcc3c0cfc03ccc3003c30f030cc0e3c38cc23c0bf02f30b0c3
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 10503365597
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c00c3cc008300e0c30c00f100008c03c000c0003c300c43002
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 22023365597
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc300ff0c3303bc0e030ccc3
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 23303365597
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2cc0080cf1333c430c2003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cff3cc30330c3cc3300ff330e0c30f300ecf308300e0cc3b30c3
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 391365597
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f330e0c03b300e0cc3830c3
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 455373597
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc400f1303c403f1c03c0c03c000c30030003c0c031
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c30c33b30ce0c30c300e00c34c30dcc00b300e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 455381597
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0c03c300c4030d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 455389597
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1f00f3f330300f0c031cccc3c3300ccc30330000c0033030cc0f330
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c34330dc0c37fcf100c34c30dcf3c7ccf10f3c70cf1f03c40cf1333c4fcf1
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0308c0c2cc008fccdff33400c20f334cccdf33340ccd3cc37f30dc33373ccd
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c30ff0c30c30cf30efcc3b30c30cc38c30ef0c38030e0c03b300ec0c3b330e
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 455397597
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c0cc30c03830c20f30800c300c340331003c4033c000c0c03c300c73002
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 455413597
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc3c000c00c30300f0c33c
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c2cc00b3c02ccc0b3cc2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 455421597
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100c340331030c4cc3130cc4033c30cf00c3c000c0c03c330f0c031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc30f30c00c30c0383c0e0c30f30c20f30b3302cf00833020c30b3cc2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 455429597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d330c4c331003c4c33c000c0c03c330f0c031
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c20300b3c02ccc0b3cc2
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 455437597
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34300230cc4cc3100cc400f1000c4033c30cf0c03c000c0003c330f0c031
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c3cc30030c3c0e0300c30c3cf30b30c20f30b33020f00b3c020c308300e
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 455461597
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf430f13c3c7f0f1300c7c031000c0c03cf00f000f1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fc03830c33c30c300e3ccf7f33dcc008f00e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 455469597
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330c3cc2cc00830c20c0380331003c4033c000c0c03c300c4033d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 455477597
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0c03c300c4033d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 455493597
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f4033d00fc4c031003c40ff10ffc033f003fc00cf0000c030f00f3c0c03c
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce0c30c3cce0c03830ce0cf380ffd33ff403fd303f4ccfd30ff73002
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 455501597
noncomputable def c527tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c4c0f1f03c430f1300c7c031000c0c03cf00f000f1
noncomputable def c527tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc4fcf1ff3c403f1f33c43cf1fc3c40cf1333c73cf1
noncomputable def c527tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c527tlll c527tllr
noncomputable def c527tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf7fff1300f7c03d0ffc73ff13cfc7f3f103fc4fff1
noncomputable def c527tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f7c0fd033f4ccfd3ccf7f33df0cf4333dcccf4c0fd
noncomputable def c527tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c527tlrl c527tlrr
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c527tll c527tlr
noncomputable def c527trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fd00ff4c3fdcf3f4fcfdff3f7c3fd
noncomputable def c527trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03b30020c03b300ecfff4fffd33ff7cffd0fff7fffd
noncomputable def c527trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c527trll c527trlr
noncomputable def c527trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33bf0ce0f338fccefcc3830ce0cc3b330e3cc38f0ce
noncomputable def c527trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c30c30f30c33c30cffce3cf3bf3ce0ff3bffce
noncomputable def c527trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c527trrl c527trrr
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c527t⟩
theorem c527tlll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlll.values = true := by
  decide +kernel
theorem c527tllr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tllr.values = true := by
  decide +kernel
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c527tlll c527tllr (by decide +kernel) c527tlll_closed c527tllr_closed
theorem c527tlrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrl.values = true := by
  decide +kernel
theorem c527tlrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrr.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c527tlrl c527tlrr (by decide +kernel) c527tlrl_closed c527tlrr_closed
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trll.values = true := by
  decide +kernel
theorem c527trlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trlr.values = true := by
  decide +kernel
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c527trll c527trlr (by decide +kernel) c527trll_closed c527trlr_closed
theorem c527trrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrl.values = true := by
  decide +kernel
theorem c527trrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrr.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c527trrl c527trrr (by decide +kernel) c527trrl_closed c527trrr_closed
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 455509597
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf40cf1003c4c0f1333c4c33c300c4c03c000c0033000cf00331
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc20c3080cc2cf308330e
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 455517597
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30330c3cc2cc00830c20c0380331003c4033c000c0c03c300c4033d
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 519365597
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c300e00c3800f1000c0c03c300c73002
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 3143365597
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc2c3c733103c4c02c0c733c00c703c00c003c0cf0331
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f003f0c3330f00f3c0c303cc0f0033c38003300c0c3
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 4423365597
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819cd066db2e111500066c401500000a0405419b6cb8000000006000540006694000066db2e0b3419b6cb8
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd0033636405400cd8d92cd00336364b39b6d99a144540002264002b6d99a10166db66686739b6d99a1
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57512577) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5999b64662a1c0336d4a68700cdb52000a66d919a68880065368aa20000c08002800040e2a2200194d800700cdb52
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd066d1d1c05419b47472cd066d1d1ca8880cda2b9ce666d919800019b4717000a033688e68880cda2b
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771376243814) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595138) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x336c03340030000), (unpackWindows 11 3 5 0x139ccb3980b39a2254451154e682cd002a00028000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57512577) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771376243814) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595138) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 8263365597
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3130cc4cc3c000c00c30300f0c33c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 9543365597
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031ccf0f3c00c4c3c00c003cc0f033c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02300bc023c080f10cc73313cc70f1
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003f308c0e3c3b003
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f30f033f00fc30ccc3003c30f
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 10823365597
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002330c4c331003c4c33c000c0c03c330f0c031
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 15943365597
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00830f13c3c7f0f1300c7c031000c0c03cf00f000f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcf0c33c03bf00e0c30ff0c3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 17223365597
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23038c0203c70f13c0b33cc0c703c00c003c0cf3331
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fc30ccc3c0ff3033c0cc03000f0030c0c0c3
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 22343365597
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8280003022ce6da3e786739b68f9e1000ada3e784b3c00cdbd19cf00336f44059b68f9e1c5d4000226400000032810000da3ca0717500066c400000000600054000669401500000a0405c00cdbd1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cf066d1f7e73c19b47df9e2e03368ac00280cda232e2e03368ac05c19b47df9ce666d30f805999b4c3e2ce666d30fa78b8006536000a0001038b8b8006536000a66d30f800019b4797
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206327304962) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x336803340030000), (unpackWindows 12 3 5 0x9cf059e005c4f172e2f39ccb3980b3c5d402a00028000), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206327304962) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 23623365597
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33130cf0c031330c4cc3c000c00330300f0033c
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330b3302cc30b3002303c40cf1333c73c02
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330eccc383c0ecf308300ecc03b3c0e
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff3cc300cfc0cc300c0c30c3cc30c3cc3
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8391365597
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c73002303c4c031003c40cf10ccf0033c30cf0c03c000c003303c0f0f33c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33f30cfcf3cc30cf0333f30f3033cf330ecc038330e0c3cc3cf3
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 10951365597
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300e00c3830f3300c400f1000c0c03c3c0f33002
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 775373597
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0ef034c0230380f3
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 775381597
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f330340f1c3c703c00c003cc0c7c0d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 775389597
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd03c70f1303703c00c7c3000c0c3000f3031
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e03cf0f3300800e3337ccdc00b00e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 775421597
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc30f3cc008f00d0c008300e00034c031003c4c03c000c0003c000c4300d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 775429597
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf00e300800e3038c0d03c70f100c403000f303cc0c7c0d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 775501597
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703dcfc4ff1ffc4c3d
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c547tll c547tlr
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cffcef338fce03cfc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 775509597
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c4033c000c00330300f0c33c
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc308f33dcc008c33d300f4f03d00cf4333d
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338330eccc38300e033083cc2cf30b300e
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cc0cf30f3cc30f3033383ccecf33b30f3
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 839365597
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc0f1c3c703c00c003cc0c4c02
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 3463365597
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cc0f3c3cfcf330080f1c3c703c00c003cc0c4c0e
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 11143365597
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3303c0f3c038c0ec3ccc0203c70f100c403000f303cc0c400e
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1031373597
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff303fcc3ff3003c300f00ff0000c033f00ffc300fc
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc30f30ff38c0f330fcf30020c0380fcd30334c3cd33f3433ce
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1031381597
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x671867d63c00550000281ce5467d63c0b9519f58f09e5467d63c15c619f58f0015467d63c15c600067dc67180019f700550006794000000006000006de9180000067ede5393519f58f0
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339cbeb1ca92ab8fac66c4b9cbeb1ca90172fac72a793cbeb1ca99e72fac72a4002beb1ca95726fac72a59c60000b990000f48ca055c60000b990154fdbf8959c9beb1ca9
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe32e0000c08002800050e5718033f9b679500cfe55ce54033f954aa28000302e4d4033f9578ce000663d2ab867ed8f66ae000663dcab8fac66c78ce3eb19b1cab800198f4b9500cfe55
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32ae00cfab3e338033eaccaae00cfab30000fdbd20c00280cfdab9ab8033eaccb9c99f55469e7267d551805c99f5546572667d55199c999f5546e4f267d551b39c99f5546
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786339086) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658113624497) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67eccfabf6f019fb7a40030000), (unpackWindows 20 3 5 0xe33995726ae155cce733ce4b9cf2790172ce4d5c9b38c57199caa795172ae4d402a80028000), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786339086) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658113624497) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1031389597
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x561867de38198619f78e02d5467de382b5519f78e0c55467de38158600067cc66180019f300550006794000000006000005de9180000067dde5005519f78e0
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x562afbc6aa598abef1aa92d6afbc6aa6b5abef1aa9c56afbc6aa40553eefc25000afbc6aa558600009990000000ca040003d232816618000266405abef1aa9
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014401) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaab000198fb0cc000663ec3260000c08002800050e000b77a543b15500cfc5d5618033f174b5500cfc5daab0fbc6ac70cc3ef1ab1ad54033f174aa28000302
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aac00cfbb3c330033eecc0003eef483000a033eeacaac00cfbb3c56a67dd51958a99f7546016a67dd518b5a99f7546ad6a67dd51998a99f7546
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733392893502) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733431667377) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfbbeef019f77a40030000), (unpackWindows 17 3 5 0x6198aab0556198aab15c56b5ad4b5a80b56618ac3315556aa2d5402a80028000), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014401) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733392893502) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733431667377) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 1031413597
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0cf3c00ff0cc3ccfcc00ff0300f0c33c
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c555tlll c555tllr
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c34cc0d30c34cff130fc40ff1300340cf1003c4c0f130cc4cffc300c4cc3133cc4ccf1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b3002cf008c3cd303340ccd33334cfcd
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03b300e0f03b3fc2cc30b3cc2ccf08300e
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c555trll c555trlr
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcc0ff30ffcc3cf30c3cf30f3cf3cc3fce0cf3b33cecc33b330e0fc3b3f0ecf33b3fce
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 1031429597
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc330f0c33c33cf0c03c000c003f003fc00c3c
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd3333400f1330c4c33133cc40ff1
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cfc0b30c2cf30b3302cc00b3c020cc083f02
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc30f30f3cc3fce0c0383c0e0cf3800f3
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1031437597
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400f103fc4c0cd033f003fc000c00ff0300f0c031
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f330c3cc03f30cf383fce33f3730020c0383333
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 1031469597
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd30ff40ff1300c400f1300f4c3fc03ff0c03c000c00ff000ff0cffc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf30f3cff3830f303fcc33ceccf3b300ecc008300ecc3383fce
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1031493597
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff100ff0c031003c43ff0000c033f003fc0c03c
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cf383fce0c3cf300230ff40ffd33ff4300e
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 1031509597
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd333f4c031003c40ff1300f00f3c000c003f003fc003fc
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce0c3cc0cf30ff08300e33ff730020cf0833ce
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 1031517597
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc403fc000c00ff0300f00ffc
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fcc33ce33ff730020c0383fce
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 1095373597
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c43fccff00fc00c003cc0f30fc
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3700dc334ff1c3c43f1cfc7ff1
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c562tll c562tlr
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fcffcef338fce3038fcdff34c0233380f3
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 1095381597
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034ff10fc73f1ffc703103c703c00c003c00c70f1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3333bccec3cffcd300b3cdc3343cd3f34c0e
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1095389597
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dffc400dcfc7cf10fc4ff1c3c703103c403c00c3030c0f0cf1
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f33b0ce33380f3f038c02303bfcdcf34fcd00080ce
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 1095413597
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03c330f03f30cccc00f30cfcc33c3000cc33030000c030300f0c03330
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0d30c34c3f1033c4ccf130034cf31003c4cc3133cf0c03130cc4c0f1
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc2ccf0b3f02cf00b3302cc30803cd30f340ccd00334c0cd333373002
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f3cc33b3ccecc3cf330e0fc3b3c0ecc0383c0e0cc3b3f0e
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1095429597
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4cc3c000c00c30300f0cf3c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf30c0383c0e0c3cf3f02cc00b3c0203c0b33c2
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c567M : Machine 4 := unpackMachine4 1095437597
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1333c400f130cc4cf31303c4cf3c300c4cc3c000c0c03c30cf0cc31
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c02ccc08c3cd3333403cdcc00800cd30334c30d30034cc0d33c340ccd
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cecf3383f0e0cc3b330ecfc3b300e0f03b33c2cc30b3cc20c03b3c0e
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f30fccf3f33cc3cc3333ccccf3c33cc0cc3c3300ccc0f33
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1095469597
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1c0f43f1cfc4ff1c0c40f100c003cc0f30f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcce03cf0f33008c0ecff4ffdfff4cce
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1095493597
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c03c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1095501597
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f70fd3fc43f1cfc7ff133c40f1c3c703c00c003cc0c7cf1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccfceff3b0f33338c0ef03bffdcff4ffd300bcce
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1095509597
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c4c33c03cf0c03c000c00f3000cf0cf3c
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00830c200ff4c3fd33ff4cf3d303f4c03d30fc4cff130cf4ccfd
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc380fc20ff0833c20f30b3cc2ccf0b3fc2
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc30f3cc3cc0cf3cf33b33ce0c33b30ce0f33b3fce
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1095517597
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff400f1000c0c03c300c40ff1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3830f3
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1159373597
noncomputable def c573tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x193263db88f2c00014f6e284c000002db893147e8400000746193262db88f2c00000f6e20c00014c000193140000000000c0000004c91830000000b6c60c02864c00019314
noncomputable def c573tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x143db88b8414c50f6e22e10c7e83db8936400050b6e22e1053142db88b84a169800063d30c5a62db88f4c64c98b6e23cf193263db88f3c0169800063d30c5a63db88f4c
noncomputable def c573tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 443266394853180) c573tlll c573tllr
noncomputable def c573tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x6e2854150053224c97c6400002460c50100001b183140400006e20c5010053000001406864c000005017e84063db7621fa1088f6dd8814c7cf6e2868000000000c501
noncomputable def c573tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x31fa0f6e24134c7e82db7594131fa0f6dd6504c7e82db8904d31fa0b6e240f4c7e83db8903d31fa0b6e240b4c7e83db8902d31fa0000640f4c7e800075941
noncomputable def c573tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1428222828313) c573tlrl c573tlrr
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 556423896817032) c573tll c573tlr
noncomputable def c573trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x53050000060264c140000180800160064e6957e85801939a5453166e24e6950053222db7e24014c18f6df89a1930018f99b6864c6e23e66d00531b8a151f4014c88f6df89
noncomputable def c573trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1fa1918f6e2327e86623db88c800001939561614c7db893a098000588b6e23200014b6c6303800052db88c0e0000222db1808000500000c0e000153246303800053db88c0e
noncomputable def c573trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2301773314) c573trll c573trlr
noncomputable def c573trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1fa1988f6cc760053224e559f9fa1900000c767e86622db31d9fa1918f6cc7614c7db88ba1b8531f0063e86e31fa063db8968014c88f6e25a31fa064e55998531f6e23e86e
noncomputable def c573trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14c7db893968dfa160063db9ba1931b88f6e6c53166e23db9b00531b88b6d4e864c0063db9b00014019394cdfa190064e53300001b88b6d4c00160063db9b
noncomputable def c573trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1847904515) c573trrl c573trrr
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 418832986) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 710612776838765) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0xf6e22db8a23db18f6e22db6e24c01936e23c018f6e22e24c92db193246000180000), (unpackWindows 10 3 6 0x31fa0531f7e865fa1614c580016a1930014c000140000), c573t⟩
theorem c573tlll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlll.values = true := by
  decide +kernel
theorem c573tllr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tllr.values = true := by
  decide +kernel
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 443266394853180) c573tlll c573tllr (by decide +kernel) c573tlll_closed c573tllr_closed
theorem c573tlrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrl.values = true := by
  decide +kernel
theorem c573tlrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrr.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1428222828313) c573tlrl c573tlrr (by decide +kernel) c573tlrl_closed c573tlrr_closed
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 556423896817032) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trll.values = true := by
  decide +kernel
theorem c573trlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trlr.values = true := by
  decide +kernel
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2301773314) c573trll c573trlr (by decide +kernel) c573trll_closed c573trlr_closed
theorem c573trrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrl.values = true := by
  decide +kernel
theorem c573trrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrr.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1847904515) c573trrl c573trrr (by decide +kernel) c573trrl_closed c573trrr_closed
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 418832986) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 710612776838765) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1159381597
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf940002a640ee00065350001385ca0405400002810000000ca05dc50000a997714d9e1b52be500066d40150d9e1b500003670bb800000000600054000669477140019b52be536786d4
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x74f0de6d2a0a0000c0abe561b3ae1af9466ceb85dc561b3ae1001c03379b405419b3ac1015186ceb0515f3678535557c00194d40ee3678535557cd9e14d5dc519b3ae1
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1193732498741) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x719b3872001d86ce1cbcaacf0df4e2a2b3c37d3b8aacf0df4e000ad9c1178a8a80cdf4ee2aa0337d3800019bb716f2aa0000c08002800040e000186edc5bcaa80cdf4e
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x115f4f0d9ab557d3c366ad55f00cd9ab03b803366ad15f00cd9ab03b93c366afcaae1b3c7a000a033768ca8ae1b3c7ae2aa66cf1ebcaa99b3c7ae2ab86cf1e8002cf0dda3
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724400028794) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3894058943234) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6cf186cccd9b6709e1a03340030000), (unpackWindows 12 3 5 0x557c8af80ee7955e2aa545400757ca771402a00028000), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1193732498741) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724400028794) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3894058943234) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1159389597
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc50100002159d140597c800018f644a23000063d9001480000050100000f856752052193e159d480000000000c00014800018f1421990001a54a102193e159d48
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4086406957e4400120063e28521948018f8a14521901a55f9100522159d419484088567506521990000628f4014818f859592102063e1656597c800001969
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 326056737249561) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14840f85621d994a200018c3e2197c001a215800053e1588760000063e14859990a00001a1a7c8640000180a231900000602000140000203804a200018c3e
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65288018f84cc00050063e1232197c018f848c04a20063e13340864018f9218001218f8568a1486463e149f9021918f8527e14864018f9218865218f8568a
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 283743761041526) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90181428315650) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x18f84001a3e158018f000180000), (unpackWindows 16 3 6 0x2199194a201288865f4086452192194800124084052104a23197c8210200148000140000), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 326056737249561) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 283743761041526) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90181428315650) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 1159413597
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281bdd066eaae111500066cc01500000a0405419baab8000000006000540006694000066eaae0b7419baab8
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba1c033759400700cdd652a1c0337594b7bb755ba144540002664002b755ba1016edd56e86f7bb755ba1
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58020481) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5419b9746000066e5c58a888006536ba2200194da2a980003022dd003363a6f7400cd8e92a0a0000c08002800040e
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba2203372ac00280cdca32a2203372acb7b99ba456bdd066e5d1800299ba456016e66e915af7b99ba456
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787079731014) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22549420265) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x337403340030000), (unpackWindows 11 3 5 0x17bdcb7b80b7ba2254451155ee82dd002a00028000), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58020481) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787079731014) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22549420265) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1159429597
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd03334cc3130cc400f1330f0c33c000c00c30300f0c031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc3c0e00f3830f3cc30b3cc2cf0080302ccc08300e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1159437597
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf0033c30cf0c03c000c0033003cc0cc3c
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc40cf1333c400f1330c4c33133cc4c0f1
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c578tlll c578tllr
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30b3302cfc0b3002033370ccdcf00800cd30c34cf0dc3037000d300340c0d3303700cd
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033b3f0e0033b330ecf038330e0fc3b300eccf08300ecf30b30c2033083cc200f083c0e
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cc0cf30f3cc30f300cccc333cc3cc3c330c0cf3033000cf3cce00f38c3ce300cf3c33
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 1159469597
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc008300e00f3800f1000c0c03c300c400fd
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 1159493597
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4c031003c40ff103fc03ff0000c003f00cfc0c03c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f300f3833ce0ff3b300230ff40ffd33ff4300e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 1159501597
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4c03df00f4f3f100fc433f1fcfc4f0f1003c430f1300c40030300f3c03cf00c7f0f1
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f30c3ccf0f33cf3803ce0cf3bf3ce3c33bf00e0c338300ef03f730023c03bf0ce
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 1159509597
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c4c33c03cf0cf3ccfcc0c03c000c00f300fcc0033c
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfd333f400fdc03f40cfd300f4c33d033c4ccf130fc4cf3d
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e0cc3833c2ccf08300ecf30803c20c30b30c20f308c3c2
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc30f3cc3cc0cf3cf33803ce0fc3b3f0ecc338c3ce
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 1159517597
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d003f4cff1033c4c3f1300f4cf3c300c4c03c000c00f3003cf000f1
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00803c203ff70ffd33ff403fdc0ff70cfd303f40cfd333f4c3fd
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3b3fce30f3b33ce03f3b30cecf338300e0ff0b3fc20fc3803ce
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff3ccfcc0ff333fcc03f330fcc3cf3cc3cc0cf3cf3cc33f3
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 10183365597
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf00fcc0ff30c3cc3fc20c0380cf3cc0080f31003c40f3c000c0c03c300c433c2
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 11463365597
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1300c4cc3133cc4cc3c000c00c30300f0cf3c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f03830f30f3cf33c2cf0080f02cfc08300e
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 2) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 391557217
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e000cc02003700d303b0f133c703100c303003c7cf1
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 8263557217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00033000c3003300373002000c0c031003c4300e
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21063557217
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003000ff00030c03830ce3000c03f130034c031000c000f0003c73002
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 21191557217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccef338033c334c02003700d0334c0e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1031557217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00f0c3c00f1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef338c02ffc400dc034c0e
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 7573217
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc38300ecc038330e03334cccd3003400cd303373002
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 71597217
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f003300fc0e3008c0e000c00d33c7cf103c4030c0c3031c3c700d
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 135597217
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033008c0e000f0f1003703100c003103c700d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7879597217
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c000fcc008f0020c038c00d0c0343031000c0c031003c4c002
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 20679597217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c33830033c008c002cc008300e3003400f100fc4c031000c000f00c0c4300d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 263597217
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cc023038003c3c400d00c303103c700d
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 391597237
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0000c300c4c00d
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 391597257
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c03800f1000340031000c0000c300c4c00d
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 391597277
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00f30020000830020c03800f1000340031000c0000c300c4c00d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 391597297
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000c00f1000c0000c300c4c00d
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 391597337
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0000c300c4c00d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 391597357
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30030c00b30020c03800f1000340031000c0000c300c4c00d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 391597377
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00f30020000830020c03800f1000340031000c0000c300c4c00d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 391597397
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cc008300e0000c00f1000c0000c300c4c00d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 391597437
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00d33034cc3130cc400f10f0c0003c000c03030030c0c031
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3c0e0c00c3c03ccc0b30c2003373002cf008300e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 391597477
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c00c3002cc008300e003c4000d000c0003c300c4c00d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 391597497
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0003c300c4c00d
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 391597537
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c00cc00dcc008300e300c400f1000c000f0000f003f1
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 391597557
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f30020c03800f1000c0003c300c4c00d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 391597577
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d30c3400f130034cc0d330c40331000c0003c300c4c331
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c3c0e0c00c0c030c30b30c2cf00b330200308300e
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 391597597
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c00d003c4c0f1033c4033c30cf0003c000c00330300f0c031
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330c3003cc00c330e0c03b300eccc3800c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 455597217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c00c3002cc008300e003c4000d000c00031300c4c00d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 519597217
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c00c000e0c00b30020c038000d30034c031000c00031003c40002
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 2) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 8263597217
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300e0c00cc00d000c0c031003c73002
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 21063597217
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000ff30020c03830ce003c403f1000c000f0300c4c00d
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 8391597217
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034c30d30cc400f130034f330300c40c30000c0f0303f0c0cc31
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3300c3c300e0f0383033ccc0b30c20f3373002cf00b3cc2
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 21191597217
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d003c403f1300340cf0000c0f0303ccc0c031
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30330f0cc30ce0f33730020c0383cce
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 8519597217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0020c038303330034300d000c0c031003c73002
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 21319597217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033000fc300ecc008f0020c33803f130034c031000c000f0003c4300d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 903597217
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333038033c0cc00dc0340f100c3031c3c4c02
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1031597237
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333003730020c038c031000c0000c0033000f1
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1031597257
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0cc300e3003730020c33800f100fc400cc000c000f0300c4000d
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1031597277
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc30ce000cc000e0c00b30020c038000d003c403f1000c40030003c000cc300c4c00d
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1031597337
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c0cc03330cccccccc00cf0000c003300ccc000cc
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334c00d33034c30d033c4ccf130cc400f1303c403f1
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b300e0f03b3c0ecc30b3cc2cc00b3c02ccc08300e
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cf0cc03330cccf30330c3383cce0c0cc3c33
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1031597357
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33034030d003c403f130034cc3100cc400cc000c000f0300c4c331
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc330f0cc3c0e0c33830330c30b30c2cc00b3c02ccc08300e
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1031597377
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034cc0d003c403f1300340c31330c400cc000c000f0300c4c331
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3c330f03830ce000cf3302cc3080302cc00b3c020cc08300e
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1031597397
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0d30c3400f100fc4c00d300c4cc31000c00cf000330c331
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3300ccc30ce0f3383033cf308300ecf00b3302cc3083c0e
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1031597477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf30020c03800f1000c000fc300c4c00d
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1031597537
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33330cf383033cc008c0cd33334300e03fc4c031003c400fc000c003f0033f0c00d
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1031597557
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf30020c03830ce003c403f1000c000fc300c4c00d
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1031597577
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330340f0d003c403f130034cc3103cc400fc000c000f0300c4cf31
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc3c330f03830ce0c0cc33c2ccf0b3f02cc00b3c0200f08300e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1031597597
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333340ff130034c0cd033f0c031000c00ff0003f000f1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0cc33330fccc33ce33f3730020c0383fce
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 2) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 2) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1095597217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3334c00d00334c0cd303c40cf1000c0c031003c4ccf1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf303300ccc33330cc3b330ecc008300ecc0383033
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1159597217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc34c30d300340c0d33034c331003c4cc31000c0c03100cc4000d
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc3c330033800330c0cf30c20c03800c2cf00b33020c3083c0e
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 8903597217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc008300e03334ccf130034cccd303c4c031003c43330000c00330cccc00cf1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c03f303fccc0cfccccc03330cccc30330cc3b330ecc0cc0cf3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 21703597217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff0cccc00ff0cf3b30020c0383033303340ff130034c031000c003f0003c4cccd
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 7687613397
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00fcc00800fd303f4300e003c7300c300c73030000c030300c030c03d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 20487613397
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73002
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 7687613597
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cccf0c031003c73330cc0f00330000c330300ccc0333c
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf0cc3b330e3033f30020c0380cfd300f4c0fd333f7300e
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 20487613597
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c43ffc0cff333fccfff03ff0cc0f033f0000c3303003fc330fc
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcc0ff0cf383fce30ffccffdcc008c3fd300f4c0fd03ff4300e
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 391637297
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fc0e000cc0200f703d3038cf103c70f1c030030c0c000cc0c7cf1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 391637397
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003cc00f30020c0380003300c400f1000c0000c30030c03d
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 391637557
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038c03300803dc0f4c0e33c40f1c3c703c00c003cc0c7cf1
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 391637577
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d00f703d03c73313cc70f1c0c733c3cf303c00c003c0cf0331
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc33c0ccc3c338f0e0338c03f30b0c23308f023cf4c020308c0e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 391637597
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf1300f400f1303c40cf100cf0c33c000c00330300f0c031
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f30c30330c3cc3ccc3b30030c03b300e0cc3830c3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1031637377
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc33330cc0b300200c08300e300f40c31003c40ccc000c0c0cc300c40c3d
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1031637397
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d003c403f1300f4c3cc33f30c0cc000c00cf003330c031
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3cffcc3f33cc3cf3cf3cc0cc03330c03830ce0f3383333
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1031637557
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c00fcc3f00f1
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef338c02ffc403dc0f4c0e
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1031637577
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf30330cfcc3fc20cf080fc20c0380f3d003c4c03d300c40030303f00ffc03cc73002
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 7653217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f103fc40ff0000c030f00cfc03ff0
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38300e0cf38cffd00ff4c3fd03ff73002
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 71677237
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c700c00c000cc0c403d
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 71677257
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303b03d30080c3c3c703103c700c00c000c00c403d
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 71677277
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3300b03d0008c0ec3c703103c700c00c000c00c403d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 71677297
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3000cc0230380c300f40f1c3c700c00c000cc0c703d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 71677337
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f133330c0cc03330c031300303330cccc33030000c0303000cc000cc
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c300f0c33c30c30c330eccc3b30c30c038ccfdcc008c0fd300f400fd033f7300e
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 71677377
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c30c3cc00800020c008300e000f4c031003c4c00c000c0000c000c4c03d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 71677397
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f70f133c7cf1c03303100c303000300f1
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0c3c30ccc3c00cc03303bc0e000fc03
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 71677477
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c659M : Machine 4 := unpackMachine4 71677497
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703c00c303000f3031
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330fc0ec0f4c023038c03
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 71677537
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff133ff0c3fc03ff0c031303f03ff0300f033f0000c030f003fc003fc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30ff0c30c30cf383fce0cf0ccffdcc008c3fd303f403fd03ff4300e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 71677557
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330fc0ec0f4c0230380c3
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 71677577
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc30c03830c30330b30020c3083cc2300f40331003c4033c000c0c03c300c4033d
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 71677597
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330cc0ec0f4c02030c0f1c3c703c00c003cc0c403d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 135677217
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330cc0230380c3c3c403d00c303103c703d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 199677217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3303800ec0380c3c0f70f100f703100c003103c4c02
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 1543677217
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0c330380c3330c03dc0f40f100c3031c3c4c02
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 7943677217
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfd003f4c0fd333c4c0f1033c4c03d300c43330cccc33030000c0303000cc000f1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3003c33c3ccf0c00cfcc30f330e0c30f300ecc008300e0cc3803c3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 20743677217
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff4c03d303f4c3fd003c43ff0300c433f0000c030f003fc00ff1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff300fcc0ff30ffc33c303f0c3fce0c03833ce0c30c3fc3
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 391677237
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce0c30cc03dcc008300e300c400f1000c000f000c3003f1
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 391677257
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0030c300c4c03d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 391677277
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x308c33dcc008c03d033c4ccf100cf400f100cc4c33130c30003000cc0030c300c4c0f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc30330c3cc30c30c330eccc3b30c30c0383cc2cf3080cc20c30b30c2c330b300e
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 391677297
noncomputable def c672tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5419f6664ad5067e96c005419f66642d5067d999005419fa5b00000000060000019f6614000067e96c0b5419fa5b0
noncomputable def c672tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6afd2ea8405abf4baa12d6afd2ea8519800009990000000ca040003f4b28101500019e54002bf4baa1
noncomputable def c672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548578945) c672tll c672tlr
noncomputable def c672trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5a99fa42e000a000103800299fa42e016a67e90b8a8280003020150033f3a4b5400cfce9ad50033f3a73098000302
noncomputable def c672trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa18033f56c00600cfd5b2a18033f56ca8c80cfb432a32001a0faa8c800683e000a033ec8ea8c80cfb43
noncomputable def c672tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979258147886) c672trl c672trr
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209033320397) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f4033c0030000), (unpackWindows 11 3 5 0x15464a8cd6b52d6a02d519856a82d5002a00028000), c672t⟩
theorem c672tll_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tll.values = true := by
  decide +kernel
theorem c672tlr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tlr.values = true := by
  decide +kernel
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548578945) c672tll c672tlr (by decide +kernel) c672tll_closed c672tlr_closed
theorem c672trl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trl.values = true := by
  decide +kernel
theorem c672trr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672trr.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979258147886) c672trl c672trr (by decide +kernel) c672trl_closed c672trr_closed
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209033320397) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 391677337
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3d30cc400f1300f4c031000c00c3000c30cc31
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30c0383c0e0c30f30c2cc00b3c02ccc0b3cc2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 391677377
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c4c30c000c0033000c300031
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008cc3d30cf4003d303c40cf1333c4c03d
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3cc20c03b3302030083c02cf00b30c2
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30c00c3cf038330eccc3830c3
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 391677397
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c4c03d330f4cc31000c0030c300c4c331
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30f0380c030c30f3cc2cf00b3302cc308300e
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 391677437
noncomputable def c676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccfc03ff0cffc330f0000c00f300c3c033f0
noncomputable def c676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4c3f133fc400f103cf0cf3c300c40cf1
noncomputable def c676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c676tll c676tlr
noncomputable def c676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc338300e0fc38cffd00ff4c3fd03ff73002
noncomputable def c676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c676trl c676trr
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c676t⟩
theorem c676tll_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tll.values = true := by
  decide +kernel
theorem c676tlr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tlr.values = true := by
  decide +kernel
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c676tll c676tlr (by decide +kernel) c676tll_closed c676tlr_closed
theorem c676trl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trl.values = true := by
  decide +kernel
theorem c676trr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676trr.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c676trl c676trr (by decide +kernel) c676trl_closed c676trr_closed
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 391677457
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7c031003c430f13ccf3f33c000c0033c0ccf0c031
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fc03830c33c30c300e300f7c03dcc008f00e
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 391677477
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33dcc008c03d033c4ccf100cf4c031003c4033c000c0033030cf0c0f1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330f300e0cc3b3cc2cc3083cc20c03b330e
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 2) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 391677497
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f30020c03800f1000c0033c300c4c03d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 391677537
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c3cc30c33b30020c0383cce300f400f100fc4033c000c00cf0300c4c33d
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 391677557
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x159800067cd2d6afb36aa6b5abecdaa9000afb36aa405400067955660000266405abecdaa90000000ca06b5519f66e401500000a0405519f66e40000000060000019f66942d5467d9b900003ecd281
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab2033ed0eaac80cfb43aab2001a0fab5a99f65362ab2001a0f800280cfb23016a67d94d8002800040e000a67d94d8a8280003022d54033f366b5500cfcd9cc260000c08b5a99f6536
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817864921) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33ec033c0030000), (unpackWindows 12 3 5 0xaab25566b5a96b5016aacc2b5516aa015402a00028000), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817864921) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 391677577
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf4ccf1303c40cf1300f4c03100cc4033c000c0033030cf000f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3ccc3830c30330c300ecc0383cc20c3080cc2cf308330e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 391677597
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c0f1033c4ccf130cf0c031000c0033000cf000f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3cc30c0cc30f30f330e0c03b300e0cc3830c3
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 455677217
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c0cc30c3083cc20c038c03d00cf40331000c0c031003c73002
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 519677217
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c300e00c38c03d000c0c031003c73002
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 1863677217
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308c023c0833d00f703dccf43f103c70f1c0c40300cc00f0ccc73f1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f330c0c3c30c00fcc0cc030c0c0033c38ccec00cf03
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 8263677217
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c4c03d330f4cc31000c00c30300c4c331
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f03830c30f30f3cc2cf00b3302cc308300e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14663677217
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc733103c70f133c0ff000c0c303cc3031
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b3fd3008f0203f70fdc0f433dccf43fd
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f3033f380033038f0e333b003
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3c3c30ccc30f0cfc3
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21063677217
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c033f0f338300e0c33830c330cf403f1300f4c031000c00cf0003c73002
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 711677237
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033031
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfc0ec0f4c0230380f3
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 711677257
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccc02303b0f300f40f1c3c7c0c00c0c0cc0c703d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 711677337
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc03dcc008300e3c030c031000c0000c0c03000f1
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 711677377
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf00e300800e303803d03c70f100c40303033c0cc0c703d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 711677537
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0c0313cff00ffc0fff0f0fc00ff0f03c000c00ff00c3f033fc
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30cf383fce0c3cccffdcc008c0fd03fc4c03d30ff4300e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 711677577
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0f3c3cf0ce30380ce333b03dc3c403dc0c403030f3c3c03c4c02
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 839677217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3303bc0ec3cc03dc0f40f100c3031c3c4c02
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 2183677217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d33c7cf100f40f100c3030c0c70f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303f0f3303bc0e03cccf3
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 1031677237
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ccc03dcc008300e00f30c031000c0000c0033000f1
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 1031677257
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff40ff1300f400fd03f30c031000c00ff000f3000f1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc30f300fcc33f30c03833ce03ff4cffdcc0083fce
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 2) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 1031677277
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd003f4003d300f4c0fd003c40fcc300c40ff0000c003f000f300ff1
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff300fcc00f30c3cc33f303f3803ce0cf38300e33ff73002003383fce
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 1031677337
noncomputable def c701tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c3cc03f30cfcccfcc00ff0000c00f300fcc003cc
noncomputable def c701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cf4c0fd033f4cff1033c4c3f103fc4c03d
noncomputable def c701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c701tll c701tlr
noncomputable def c701trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcecf33833ceccf383f0e33ff730020c03b30ce
noncomputable def c701trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff30cfcf33f30ffcf3cf30c3cf30f30f3cc03f3
noncomputable def c701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c701trl c701trr
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c701t⟩
theorem c701tll_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tll.values = true := by
  decide +kernel
theorem c701tlr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tlr.values = true := by
  decide +kernel
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c701tll c701tlr (by decide +kernel) c701tll_closed c701tlr_closed
theorem c701trl_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trl.values = true := by
  decide +kernel
theorem c701trr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701trr.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 2) c701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c701trl c701trr (by decide +kernel) c701trl_closed c701trr_closed
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 1031677357
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd03fc4c03d03cf4c03103cc403cc000c003f003f3000f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc3fce0c3cc0cf30ff08300e33ff730020cf0833ce
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 2) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 2) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 1031677377
noncomputable def c703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc40c31330c40fcc000c003f000f30c031
noncomputable def c703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd333f4cc3d03fc4c03d030f4cf3d
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c703tll c703tlr
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc3cf30cfcc00f30cf383fce0c3cc300eccf0b3fc20fc0b3002cf0080f02cfc083c0e
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c703t⟩
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  decide +kernel
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 1031677397
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf303ccc30f30c33b30020c0383cce300f400f100fc403cc000c00cf0300c4cf3d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1031677477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3cc008300e0c33800f1000c003fc300c4c03d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 2) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1031677537
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c40ff1300f40ffc000c00ff000ff0c031
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcc33ce33ff730020c0383fce
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 2) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 1031677557
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f40ff1300f4c031000c003fc03ff000f1
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc30f30cfcc33ce33ff730020c0383fce
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 2) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 2) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 1031677577
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd03fc4c03d03cf4c03103cc403fc000c003f003ff000f1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30ff3830f3033cc3fc20c03833c233ff7300203f0833ce
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1031677597
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c40ff1300f40ffc000c00ff000ff0c031
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc33f303fcc33ce33ff730020c0383fce
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1095677217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff40ff1000c0c031003c4c03d
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3830f3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1159677217
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300203cf400fd033f400f1000c0c03103cc4c03d
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc30f3033cc300e0cf080fc20ff0803ce
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 8903677217
noncomputable def c712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc73f30000c00f300fcc0c031
noncomputable def c712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038cffdcc008ccfd33cf4c0fd033f4c3fd
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c712tll c712tlr
noncomputable def c712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cc3cc3cf3cf3cf3fcecc33b3cceccf3830f3
noncomputable def c712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3f3ff3ccfcc0ff30ffcc03cf
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c712t⟩
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  decide +kernel
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 21703677217
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffd300f4c0fd30ff400f1000c00ff0300c40ff1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ff300ffc30f30c03833ce0ff3833f3
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 2) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 2) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 4231861217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e000f0030008c02c334ccdf334c0e
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 4231869217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e000f003003b00ef3340023008c0e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 4231877217
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0c303100c303030c00f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c003c00c00f3008c0e3337ccd000bc0e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 4231893217
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f100cc03330000c03030cc0c33330
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0033003f300e0cc3b330ec000b3002303340ccd33334300e
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 4231901217
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30302c300b3c02c000800f100337300200cc4c031330c40c30000c030300f0c0c331
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc30f3003c030330c0ccc0f3000c300e0f03830c20030b00c2cc308cc03
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 2) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 2) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 4231909217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0200c0b3002003370002c3008cc3130cc43c30000c03030300c400f1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f3300cc3033003c3c0e3000f30c2ccc0b00c20c0380c03
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 4231917217
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c02cf00b0002003c400cdcc008c031330c40c30000c030300f0c0c331
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303cc30f00c0cc3033003c3c0e3000f30c2ccc0b00c20c038cc03
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 4231949217
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f0c303100c303030c00f1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c003c00c00f3008c0e33f7cfd000bc0e
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 4231973217
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f4c031003c40ff10cfc00ff0000c0303000fc03ff0
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c33ce0ff38c003c000b300230ff40ffd33ff4300e
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 4231981217
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3000c303030c3031
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7ff10fc73f13fc703d
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c723tll c723tlr
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f003003ffcef338fce000fc0e3008c0efff43fdcff4ffd0008cce
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 4231989217
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c02cf00b0002003c400fdcc008c031330c40c30000c030300f0c0cf31
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0f33c3ccf033300c0f033003c300e0f03b03c2cfc0803c2ccf08c003
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 4295893217
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c300f3000cf0020c038300330008000dc00083031000c0c031003c73002
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 4295973217
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd300f4c0fd03fc400f100fc4003d300c40ff00ffc030f0000c000f00cfc03031
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c300f3000c33ce0ff3830030c03b30023c00b000203ff4cffd3000830ce
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 4551893217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf10ccc33330000c3303000cc0c031
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c330eccc38c033cc008300e03334cccdc000b300e
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 4551973217
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc40ff0000c330300cfc03ff0
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce300cf300203ff4cffdc0008300e
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 4871861217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dffc400dcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b033300bfcd000b3cdc3343cd3f34c0e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 4871869217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 4871877217
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdffc700dcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf003c033c0cf00f333800e30380023f37fcd300bcce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 4871893217
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c43cf0cf3c030f00fcc33f30cc3c3333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf340ccd3333400cd30c34cf0d30334c00d333c4c3f1303c4c33133cc400f1033c4cc0d
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03b33c20c03b3cc2cc30b0cc2c0f0b3f02ccc0b0f02cf00b0002cc00b0c02c0c0b00c2
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0f3303cc30f33ccccc3330cccc00fcf33b3f0ecc33b330ecf038330e0fc38c033
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 4871909217
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1330c4cf31003c43cf0000c000f00c3c0c031
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c020c00b300203008000233034cf0d00f370002
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceccf08300e0f03b3f02cf0080f02c3c0b03c2
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f0003cc00f3303ccc33000ccc033030cccf33
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 4871949217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1c3c43f13fc7cf0c0c70f000c00f033c00f1
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ff338033c0ccc02303bffdcff4ffd0008cce
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 4871973217
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400f103fc4c0fd03fc03ff0000c030f00cfc0c031
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce300cf300203ff4cffdc0008300e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 4871981217
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7ff1c0f73f1f3c43f13fc70f1c0c40f133c003003c30f0f3c0cf1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00fff3bcce3f38033f038c02303bffdcff4ffd0008cce
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 4871989217
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc000b300230cf4cf3d00ff400f100fc40cf0000c030f0300c4c03d
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c030f300cc033303ccc300e0c3383cc20c3080cc203f083cce
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 4935845217
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccc0ef03b0330008cf1f3c40f100c3031c3c4c02
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 4999845217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00c3cc03303308300e00ccf30020030800f1000c0c031c000830c2
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 5063853217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c03cf00338c0330c3cf0002cc00800f1000c0c03100034300e
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 5063893217
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c03cf00338c0330c3cf0002cc00800f1000c0c03100034300e
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 5063973217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f403fd000f403f103fc4c03d300c40ff00ffc030f0000c000f00cfc000f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f00f3cc0330cf383fce0c3cc300e0033b000203ff4cffdcc00830ce
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5511845217
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fc0e3008c0e000f0f133c703100c303003c7cf1
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 5831893217
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1f03c700f1303c40cf1300c4c330f0cc00330000c03030c0cc000f1
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00fc00ccc00f3cc38330eccc3bf30e0c03b00cdcc00bfcf1cf3c4fcf100337300e
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 5831909217
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3b46d55e878ed1b550000000ca04a860003b4d7a18000ed354fa80768e001500000a0405a80768e0000000006010c9800018043ea01da3810f40000281
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e828000302000a00010390a50ed17d952943b45f64a82800030200143b45f65e850ed17d9429e3b46d554a78ed1b5553d0000df640a50ed17d9
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44978477909) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x529568d94f80a780764467a1568d94f80a55a3653e429568d94f90f45a3653e53d168d94f90f40076c32000168d94580540076c3253d001db0c80055a3653e
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10a78ed8aa3529e3b62a8c0028ed8aa37a1e3b62a8c0a78ed8aa353d0001985ca86000099b529e01d9118054000661743d0001985de86000099b
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1144475051078) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2097957307406) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b440018000), (unpackWindows 16 3 5 0x529e853c0a7bd0f7a1854314a5214a0294f42800529e843d002a00028000), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44978477909) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1144475051078) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2097957307406) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 5831981217
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cc00f303bc0e03f70fd3008cce
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 5831989217
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28f73de500183dce3b40004f73da50000000ca040004e33da52a9c000f754004ee719d8017201ee7c0004c67b998000000006014ea80001800013b9ee6600550000281
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a9c0002a6c0028f7ccab00013d9920c0004e3648301540019c5c0006e7b6160001b9c6cc80006e7b3022a8a0000c08000467b302000a0001438055007be3a
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693923565) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e7b8cf601ee7b98f739c67b9c40018000), (unpackWindows 4 3 5 0x2a9c02a80028000), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693923565) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 6151853217
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003cccec034c02303bcce
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 6151869217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d3fc43f1cfc7ff103c7cf0c0c70f000c00f033c30f1
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b0330338c02303bfcdcf34fcd000b0ce
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 6151909217
noncomputable def c750tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310f3c0c3f033fc030f0000c000f0303c0ccf0
noncomputable def c750tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00343ff13003403f130cc4cf31003c433f1
noncomputable def c750tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c750tlll c750tllr
noncomputable def c750tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf37c0cdf3334cf0df3034c30df0c37cf0d
noncomputable def c750tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0b3c023f008f002f3f343002cc0083c02
noncomputable def c750tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c750tlrl c750tlrr
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c750tll c750tlr
noncomputable def c750trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0eccf0b3fc20c03b30c203c0b3f023fc0b3cc2
noncomputable def c750trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00ccf3ce3c3383cce3f338ffce
noncomputable def c750trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c750trll c750trlr
noncomputable def c750trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cccf33c03ccc333c30cccc33c0ccf0f33
noncomputable def c750trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c3c0f30c3c300fc3fcc000f3003ccc0f
noncomputable def c750trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c750trrl c750trrr
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c750t⟩
theorem c750tlll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlll.values = true := by
  decide +kernel
theorem c750tllr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tllr.values = true := by
  decide +kernel
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c750tlll c750tllr (by decide +kernel) c750tlll_closed c750tllr_closed
theorem c750tlrl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlrl.values = true := by
  decide +kernel
theorem c750tlrr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlrr.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c750tlrl c750tlrr (by decide +kernel) c750tlrl_closed c750tlrr_closed
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trll.values = true := by
  decide +kernel
theorem c750trlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trlr.values = true := by
  decide +kernel
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c750trll c750trlr (by decide +kernel) c750trll_closed c750trlr_closed
theorem c750trrl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trrl.values = true := by
  decide +kernel
theorem c750trrr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trrr.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c750trrl c750trrr (by decide +kernel) c750trrl_closed c750trrr_closed
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
