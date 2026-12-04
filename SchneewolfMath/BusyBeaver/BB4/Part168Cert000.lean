import SchneewolfMath.BusyBeaver.BB4Partition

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
