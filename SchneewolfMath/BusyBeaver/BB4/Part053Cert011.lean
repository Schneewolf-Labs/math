import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c793M : Machine 4 := unpackMachine4 21504773207
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc433d3008fc000000c03300031
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 22794373207
noncomputable def c794tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10688a04002800982800000008a06b3c000981800000000400000260d1002cf0002606313c0009818
noncomputable def c794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16604c2b86b3c00179a9c4f0005e6a713a80179a9000a983e6a4b3a80179a9acea005e6a4b3c00179a9
noncomputable def c794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1246869) c794tll c794tlr
noncomputable def c794trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xacea00255080598130c3e2cea0025508002800050a9e2604c2b86b3c0000302c4f00000c08002a60d50a
noncomputable def c794trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15404c1ede7550000ba79e140002e9e78300004832cf0002550a7598000c5e9e2600031780550000483
noncomputable def c794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3382957872450) c794trl c794trr
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704085813985) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098340048000), (unpackWindows 11 3 5 0x189e2b3c1678c4eb59d4b3acf139d6602cc0028000), c794t⟩
theorem c794tll_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tll.values = true := by
  decide +kernel
theorem c794tlr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tlr.values = true := by
  decide +kernel
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1246869) c794tll c794tlr (by decide +kernel) c794tll_closed c794tlr_closed
theorem c794trl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trl.values = true := by
  decide +kernel
theorem c794trr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794trr.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3382957872450) c794trl c794trr (by decide +kernel) c794trl_closed c794trr_closed
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704085813985) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 22810373207
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xe3308fc2300833d0008f0233c40310cc4cc000000c03f00ff1
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffcfcf333c3cf03fc0cffce00cff0ef038f0ef338333
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 22813573207
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc203f4ff10cf4c020cc4fc000c4cc000000c00f00cf1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffccff03f30fcf3fc3cf033cccfccef03bf0eff3b3f3
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 22842373207
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83c23f08f020cf4c0233083f10cc4cf13f000000300cc000c4ff1
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff3f3c0fc0ffcccfffec0cc3fe33fbcfe3ffb0f3
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 22845573207
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc20ff4ff10cf4c020cc4fc000c4cc000000c00f00cf1
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfffc3ff03fccfccffc3cf033cccfcfef0fbf3efffb3f3
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 24064773207
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc433d3008fc000000c03300031
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 25344773367
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf023308c020cc433d0c08fc00f30cc000000c00f00031
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccfccf30fcc0f3c0cf333c3cf3f3
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 25344773567
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc20f08c020cc433d3c08fc00ff0cc000000c00f00031
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fc3f3cfcf0f3c0cf33333ccff3
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 2307981207
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331f00c43331cccc430c0cc300c0c0000030000f03000031
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc00ffc308330efcc383002cc008033d3f3c7fcf1f0cf4f0c2
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 3587981207
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1c33c4f3310ccc73331fccc730c0000c7c0c000000c0c00c3030031
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033f003f330efc308330efcc3bc33d0c008033d3f3c7fcf1c0cf4f0c2
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 4867981207
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc730c0000c7003130303c0c00000000c0c030030c0
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c40cf1c33c4ccf1cccc4f33130cc7c3310ccc7f331
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30bc33dc0008300200cf7033dcf3c4fcf1ff3c4c33d
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c0033300ccc00fccc38f30e3c30bf0c20cc3bf30e
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 6147981207
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc433313ccc430c000000c0c0f03000031
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003f0033300cff0c200cf430023c308330e
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 17667981207
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f331033c43331cccc4f3310c30330c000000c0c0f03000031
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033f00fff0c20cc3bf30e0c00b3002ff3c4033df0cf4f0c2
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 24067981207
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc03f0c008f0c20cc383331033c430c000000c0c0000c4033d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1031181207
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1000c4c0310000030c0cc300c0f1
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc330e3cc3bf30e0c00b300200cf4c33df0cf7300e
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 2314381207
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf1ff3c43cf1333c7ccf1cf3c70031033c730c00000030c0000c70cf1
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cf000fccc38f30efcc38c0c2f030bc33dc0cf4c33d0c008330e
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 12554381207
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cc0c20cc38c033033c4033d0000030c0000c43002
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 15114381207
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc400f1cccc700310ccc4f331cc303c0c00c3033000000003000303000031
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c7ccf1c33c4ccf10f3c4f0f1fc3c430f1303c7c0f1cc3c40cf1
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c2f030bc002f0cf4c0020c008033dc0cf4c03d000f7003df00f4c33d
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003ff00ff00333cc3bf30e300cff00e0cc3b300efc308300e3c03b330e
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 25354381207
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c230f08033d03cf430020ff0000310000030c00cf000cf1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff003fc03ff03ff303ccc3f30cc383f0e300cccff3
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53186) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53186) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1037581207
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33330080f10cf4fc00000cc000c4f02
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1043981227
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3c08c0ec0cc33d00c40f13f000000c00cc00030c02
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1043981327
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf403103c4fc00000cc00030c02
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1043981347
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf403103c4fc00000cc00030c02
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1043981427
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00f003103c4cc00000c003c00fc0
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3008f02303b033
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1043981467
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf403103c4fc00000cc000f0c02
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1043981547
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf403103c4fc00000cc000f0c02
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 1047181207
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f02303b0330cf40f100f4fc00000cc000c4c02
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 2330381207
noncomputable def c821tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2abe9a6e8a0aafb5ada282abfb6b68a0aafd36da28000a00268a0aaf812da28000000004000004a1ba180001496e860aafa5ada28
noncomputable def c821tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaae5374c482ab896d3120aae35b4c482ab9b6d3120aae6e92c402abfba6e8a0aae2692c402ab8da4b100aae0134c48
noncomputable def c821tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734362450472) c821tlll c821tllr
noncomputable def c821tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x553698ff1000bba3eea40555258ff101549a63fc4000013479500009a3ca04000437428100012dd0a04002b68fba9
noncomputable def c821tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x269281600014940c08002800050a0001494205805553747fd015496d1ff405535b47fd0155b6d1ff40004a10302
noncomputable def c821tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22932983793) c821tlrl c821tlrr
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c821tll c821tlr
noncomputable def c821trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaafa692562000b496d548002b69285e000bba4a17805bd37493e016e96d24f805bb5b493e016fb6d24f8002ca1b552
noncomputable def c821trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32692dc32abf4dd15880550000483000d494370caafb5b45622abfba49588aaf81345622abe96d1588aafedb4562
noncomputable def c821trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734362412386) c821trll c821trlr
noncomputable def c821trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15f525ad6d357d54dd372d5f500096d357d404b5b4d5f535b4dcb000dba4b70d5f50134dcb57d496d372d5f56db4dcb
noncomputable def c821trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x556e92e6f015549439bc0552692e6f0154da4b9bd5f5369b6d357d5b6b5b4d5f5536d6d357d49a6db4d5f56e9b6d3
noncomputable def c821trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1508931983059) c821trrl c821trrr
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 862531011) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672352574) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x6e9b6d369a6e92dca1ba6e9b6d1ada25b40269ba49b492692a4a14db76d6b5ad4b5a04b40048000), (unpackWindows 4 3 5 0x2abe02a80028000), c821t⟩
theorem c821tlll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlll.values = true := by
  decide +kernel
theorem c821tllr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tllr.values = true := by
  decide +kernel
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734362450472) c821tlll c821tllr (by decide +kernel) c821tlll_closed c821tllr_closed
theorem c821tlrl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlrl.values = true := by
  decide +kernel
theorem c821tlrr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlrr.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22932983793) c821tlrl c821tlrr (by decide +kernel) c821tlrl_closed c821tlrr_closed
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trll.values = true := by
  decide +kernel
theorem c821trlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trlr.values = true := by
  decide +kernel
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734362412386) c821trll c821trlr (by decide +kernel) c821trll_closed c821trlr_closed
theorem c821trrl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trrl.values = true := by
  decide +kernel
theorem c821trrr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trrr.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1508931983059) c821trrl c821trrr (by decide +kernel) c821trrl_closed c821trrr_closed
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 862531011) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672352574) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 15130381207
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc00c30330c00f3033300000033000cf00000c0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x2330f4033d30cf43cf100cc430f1033c4c03d
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0e3c0380c0e0f038000e0f00830c20f308300e
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f30cccc03f330fc0c333cc380033300cccc33
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 2333581207
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3cfcf0333038f0eccccc0203c433d3f000000c00cc000c4f02
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 4893581207
noncomputable def c824tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73c03f03fc03303cc000000c0c3003c0
noncomputable def c824tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7f310cc73313cc40f1
noncomputable def c824tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c824tlll c824tllr
noncomputable def c824tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfcf40fdc3f733d3fc7ff10cf4f3d
noncomputable def c824tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c008c020c0bffd0ff73fd3ff4002
noncomputable def c824tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c824tlrl c824tlrr
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c824tll c824tlr
noncomputable def c824trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038fc2ff0800ef3083c2030b0c2330b3c2
noncomputable def c824trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcef3383ce3f380ce0c38f0efc38cce
noncomputable def c824trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c824trll c824trlr
noncomputable def c824trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fcf3f3003c0f3c0cc333cccf0f3
noncomputable def c824trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cf0ff03c30fcc3ff0f
noncomputable def c824trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c824trrl c824trrr
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tlll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlll.values = true := by
  decide +kernel
theorem c824tllr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tllr.values = true := by
  decide +kernel
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c824tlll c824tllr (by decide +kernel) c824tlll_closed c824tllr_closed
theorem c824tlrl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlrl.values = true := by
  decide +kernel
theorem c824tlrr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlrr.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c824tlrl c824tlrr (by decide +kernel) c824tlrl_closed c824tlrr_closed
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trll.values = true := by
  decide +kernel
theorem c824trlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trlr.values = true := by
  decide +kernel
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c824trll c824trlr (by decide +kernel) c824trll_closed c824trlr_closed
theorem c824trrl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trrl.values = true := by
  decide +kernel
theorem c824trrr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trrr.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c824trrl c824trrr (by decide +kernel) c824trrl_closed c824trrr_closed
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 8733581207
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3cf3f3c0ccc0e3c3b33330080f10cf4fc00000cc000c4f02
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 11293581207
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08c020cf40023c080310cc4cc000000c03f000f1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f333c3cf0333c380330ccf3f3
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 15133581207
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c40f100f4cc00000c003c00fc0
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3cfcf0333c08c0e3c3b333
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 21533581207
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080f10cf4c023f0003100000c03300331
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33fcccf0f33038f0ec0cf3f3
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 24093581207
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0833d30080310000cc03f000f1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3f300ff3333038f0ec0cf0f3
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1059981247
noncomputable def c830tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c033f0c03f303fcc00c30330c000000f000fc000f0c0
noncomputable def c830tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff30f3ccfcf30ffccfc330fccc3cc33f30c3c333fccc
noncomputable def c830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c830tlll c830tllr
noncomputable def c830tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc4fcf1ff3c403f1fc3c40cf1f00c7c0f13c3c7ccf1
noncomputable def c830tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf4f03dfc0f4033df00f4303d03fc4fff1fffc7303d
noncomputable def c830tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c830tlrl c830tlrr
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c830tll c830tlr
noncomputable def c830trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f730fd3c3f7f0fd003f7c0fdcccf4f33dfccf430fd
noncomputable def c830trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fdff3f403fd0f3f73cfd3f3f7c3fd
noncomputable def c830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c830trll c830trlr
noncomputable def c830trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfb3002cc0fbf03e3fff7fffdf3ff43ffdcfff43002
noncomputable def c830trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cff3fe0fffbfffe0f3fbfcfefccf830fefc3f833fe
noncomputable def c830trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c830trrl c830trrr
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c830t⟩
theorem c830tlll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlll.values = true := by
  decide +kernel
theorem c830tllr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tllr.values = true := by
  decide +kernel
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c830tlll c830tllr (by decide +kernel) c830tlll_closed c830tllr_closed
theorem c830tlrl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlrl.values = true := by
  decide +kernel
theorem c830tlrr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlrr.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c830tlrl c830tlrr (by decide +kernel) c830tlrl_closed c830tlrr_closed
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trll.values = true := by
  decide +kernel
theorem c830trlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trlr.values = true := by
  decide +kernel
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c830trll c830trlr (by decide +kernel) c830trll_closed c830trlr_closed
theorem c830trrl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trrl.values = true := by
  decide +kernel
theorem c830trrr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trrr.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c830trrl c830trrr (by decide +kernel) c830trrl_closed c830trrr_closed
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 1059981287
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f100cf400313cc30ff0c033c4f3c03ff00f0c00000030c03f300f00c
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f3f3fcfc0f3300cfc033f33cc3f3e0c3f830020fcf40cfd0ccf83cfe
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 1059981327
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x31f333fcc3c30c0cf033f0cff03cc03f03f000003c00330000c
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33ff8f3e33fb0333c080fd300833d0fc4c3d3cf4c3e
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 1059981347
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff33f0cf330031ff03cc03f03f000003c003303c0c
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03333f8ffeccccf0230f80fd0cf4f3d3008f3e
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 1059981367
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff33f0cf330031ff03cc03f03f000003c003303c0c
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03333f8ffeccccf0230f80fd0cf4f3d3008f3e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1059981427
noncomputable def c835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fc0ff00cc00003c00fc03cc0
noncomputable def c835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40f1f3f3ffc00c43f1
noncomputable def c835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c835tll c835tlr
noncomputable def c835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ffdfff7cfdfcf40fd33f43fd
noncomputable def c835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccffe30f8f3e33fb033
noncomputable def c835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c835trl c835trr
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tll_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tll.values = true := by
  decide +kernel
theorem c835tlr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tlr.values = true := by
  decide +kernel
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c835tll c835tlr (by decide +kernel) c835tll_closed c835tlr_closed
theorem c835trl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trl.values = true := by
  decide +kernel
theorem c835trr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835trr.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c835trl c835trr (by decide +kernel) c835trl_closed c835trr_closed
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 1059981447
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fc3fff0f0fc3c0f0f33c3f3f3f0c03f30030c000003f0003c303fcc0
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf7f33dfc0f4033d0ccf403f103fc40cf1fc0c7f0f1ff3c4f03d
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff43ffd0cff4f3fdfcff4fcfdff3f40cfd3c3f7f0fd0f3f403fd
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc0330f3f833fe0fff8333efccfbf002ffff43002fc0f830fe
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 1059981547
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d03c43f1fff3f3cf3f0031ff03cc03f03f000003c003303c3c
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33ff8f3e33fb0333c08ffd3008cfd3cf40fd0ff4c3e
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1059981567
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1fff3f3cf3f0031ff03cc03f03f000003c003303c3c
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf03333f8ffeccccf0230f80fd0cf4f3d3008f3e
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1063181207
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c4f0f1fc3c40cf1fc30000310000030c03c303f031
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f7f33d0c3f4f0fd00cf4333d00fc40ff13c0f4f33d
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff40ffd0fff4fffd0cff4f3fd3f3f7fcfd00ff7f3fd
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc33fe0fff8c033fccf830fefc00bf03e0ccf83cfe
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 2346381207
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1f00c40cf13f3c730c00000300000c3000031
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f0ccfbf33e300ccf0c2f0cf43002cc00bf0c2
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 15146381207
noncomputable def c841tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1ff3c403f1033c4f0f1fc3c4fcf1cf300f0c0fc30030c0000033000cc3000031
noncomputable def c841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff40ffd0cff7fcfd00ff4f3fd0f3f7f33d033f4333d00cf7c33d3ccf4fcfd
noncomputable def c841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c841tll c841tlr
noncomputable def c841trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf830fe0ccf8f03efc0f8f33e3f308f0c2fc30830023fff7fffdfc00bfcc2
noncomputable def c841trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00ffc33f300ccfffeffffbc033fcff833fe3cff8fcfefc3f83cfeff3f83ffe
noncomputable def c841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c841trl c841trr
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c841t⟩
theorem c841tll_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tll.values = true := by
  decide +kernel
theorem c841tlr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tlr.values = true := by
  decide +kernel
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c841tll c841tlr (by decide +kernel) c841tll_closed c841tlr_closed
theorem c841trl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841trl.values = true := by
  decide +kernel
theorem c841trr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841trr.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c841trl c841trr (by decide +kernel) c841trl_closed c841trr_closed
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1069581227
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c70cf1333c70031fcf300031033c733ccf033033ccc003000000c30330c030330f3cc
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3300ccf0f33ccf8333ecccfbf33ef0cf7033d30cf7fcf1cf3c4fcf100cf43002
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 2) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 2) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1069581327
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300803103c433d0c30ccc0000cc03f00fcc
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf0f3f3cf3f3f0cf33330f8f3ec0cff33
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 1069581347
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10cf4c023330fcc0000cc03f00031
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3c3cfcf3cfcf3333cfb033f0cff33
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 1075981247
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf3e3c08c3ec0cc33d03c403d03300003300fc000c4c02
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 1075981327
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf3e3c08c3ec0cc33d00c40f13f000000c00cc00330c02
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 1075981427
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c3303cc00003c00fc00fc0
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fff003103c43fc03f0cfcf3f0ffc
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fdf0f433d3cf4cfd
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cccfe3c08c3e3cf8ffe
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 1075981447
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fd0fc4c3d0cf43fc00c4fc00000cc003f00f1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33ffb033ccccc3e3cf8c020ff4ffd3c08cfe
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 1075981467
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33cf8f0230fb0330cf403103c4fc00000cc003f0c02
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1075981547
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c40f10fc40fc0000cc03f003fc
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cccfe3c08c3e3cf8ffe
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1079181207
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc433d03f40310000cc03f000f1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cccfe3c08c3e3cf8ffe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 4925581207
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0b003e00cf40f3d0c008003103cc403c00000030c00cf000cf1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033ccccf33033c3f3e300cc0f3ec0cf8333ec3cf8c0f3
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 8765581207
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f0f3cfcf03330f8f3eccccc0203c433d3f000000c00cc000c4f02
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 11325581207
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f083020cf4c023c080310cc43c00000cc03f000f1
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033f0f30fcf3333cfb03303cf3f3
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 21565581207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080f10cf4c023f000310000cc00f00331
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03fccfc0ffcccf0f330f8f3ec0cf3f3
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 24125581207
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0833d30080310000cc03f000f1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f303ff33330f8f3ec0cf0f3
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 2304789207
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33100cf40031300c40331c030030c00000300000030330c0
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c3f3cc2300ccc00fcc3080cc20c00b30020c3083cc2
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 3613589207
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cc40f10fc40310000cc03f03031
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308c02ccf40fd0ff4f02
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f3b033ccccf0ecf08fc23038cce
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 3645589207
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cc40f10fc40310000cc03f03031
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308c02ccf40fd0ff4f02
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33ffb033ccccf3ecf08fc230f8cfe
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 4864789207
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0080002c000b033d30cc4033d30cf40331000c700310c30000000030300c0cc3030331
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30f00c3f030f0003c0033300ccc00f0f30b0cc23330b30c2c030830c20330b3cc2
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 6144789207
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc40331c0cc4003130f03c3c0c00c403c00c30330c03030000000030300c0f030303c0
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33d00cf7033d3fcc43f31cfcc7ff3133cc40f31c3cc4f3310ccc73331fccc7cf31
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c2ff30833c2cf30bccc20f308fcc2c330bf0c20330b30c20c00830c23c308ccc2
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cff0c3cc0cfc0c3fc00f00c3cc30fc003c00f3c03cf0033fcf080033300ccc00f
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 8704789207
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30fc3cf033cccf3f33c0833d3008fc00000cc000c40c2
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 9984789207
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30fc3cf033cccf3f33c0833d3008fc00000cc000c40c2
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 11264789207
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc20008c023c080310cc4cc000000c03f0033d
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcc33300cf033cccc00f
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 12544789227
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc23008f020cc40cc00c433d00303c03f000c00000300330030c
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30fc3cf3333ccf0333f0803330cf3f3
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 12544789247
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc23308c0200f433d3c080cc00c4cc000000c03f00331
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 12544789287
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203080cc00c4cc000000c03f00331
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 12544789327
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc23308c020cc433d3c08fc003300c000003003300031
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 12544789347
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203080cc00c4cc000000c03f00331
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf333c0ccc333ccc00f
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 12544789367
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20308cc20c0833d3008f0200c4fc00330cc000000c00f00331
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30f0fcc0f3c3cf333c0ccc333ccf3f3
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 12544789387
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f08f020cf4c0203080cc00c4cc000000c03f00331
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3cc333c0ccc33cccf3f3
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 12544789487
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f080330308c023c08cc20cc40fc00c4cc000000c03f0033d
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f30f303c30f3c3f3f3003cf3330cf333c3cf00f
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 12544789527
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc23308c020cc433d3c08fc003f0cc000000c00f00031
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3cf33c3ccc3300cf033cccf3f3
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 12544789567
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f08fc20308c023c08cc20cc40fc00c4cc000000c03f0033d
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c30fcc3f0cf003f0f3cfcf33330cc3333ccf00f
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
