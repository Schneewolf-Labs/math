import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def c800M : Machine 4 := unpackMachine4 20523675277
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332f0f4cc1f307c320307fccf0073cc00c03cc3f330c1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0fe3cfbf3ec3fbc3e0cfbcf2fcc8cf230fb33e
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 20523675297
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0f04fc1f0f40c100c03f00f30cc1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc33e0cc8cf23fc80ff
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 20523675337
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33e33fccf2fff43323fcbf3d3f07c3d03040300cc03cc3307cfd
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 20523675377
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fc833233c833ef3f4fc1f0f40c100c03cc3307ffd
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 20523675437
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c13f040c13ff3ffc3304cfcf3f03f000c3c30f0f03fc
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccf23fcbffd33f7cfd0cc833e
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 20523675457
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04fc1f0f40c100c03f00ff0cc1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cf8cff0ffccf23ff7ffd0cc8ff2
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 20523675477
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320304cc1f0f7ffc00c03fc3ff3c01
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcfe33fc33e33c8c3ef0f8cfe
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 20523675497
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0cc8cf20cf8cc100c03fc0307c3d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 20523675537
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc33e33fccf2fff43323fcbc3d0f04fc103040300fc03fc3307cfd
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 20523675557
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cf8cff33cbffd0cc8ff2f0f43c13f040c100c03fc3307cfd
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 20523675577
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4fc1f0f4cfd0304cc100c03f00ff03c1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cf8cff0ffc3f2fff433233c8ff2
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 22187675217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4cc100c03300304fc1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fcff2fff433233c833e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 22827675217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4fc1f0f4cc100c03f003043c1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fcff2fff433233c833e
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 24747675217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4cc100c03300304fc1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc33e0cc8cf23fc83c3
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 25387675217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4fc1f0f4cc100c03f003043c1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc33e0cc8cf23fc83f3
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 110723257
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323307cc100c8c01030700c00c303000070c1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcf8c03c0f833e3ccbf3200fb33e
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 110723277
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cc1f30403230040c100c3030c0330c1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33efcc803ec0f8f3e
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 110723297
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbcc10ccb0c100c300c0304cc1
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c003330cf3efcc833eccfbf3e
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 110747337
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc30cc803e0cf80c13304c3000c3030c0300cd
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 110795337
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3300f000c0c303cc03f0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30cf8303330c0cd33043c13f04332
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 110827337
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33e0cc8c3ef0f8f3e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 110875337
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc30f0c33233040fd0cfb30c033033000c0c30c0300c1
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 110747437
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0cc8cc1f3040cdc0f00c100c303030c30c1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33e3ccbf3200f8f3e
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 110827437
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0cc8cc1f3040fdc0f00c100c303030c30c1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc30cfb33e3ccbf3230f8f3e
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 110723457
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cc1f30433230040c100c3030c0f30c1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33efcc803ec0f8f3e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 110723477
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cc1f304c32f0040c100c3030c0f30c1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc30cfb33efcc8c3ef0f8f3e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 110723497
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323307cc10cc80c100c3030c0f30c1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3efcc833eccfbf3e
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 110795537
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f30fccff03f000c00f033c0ff0
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c303330c3320f04fc10f3433e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 110875537
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30cf8cc30f0c3fd33043c13f04332
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 110747577
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f307c0dc0c80c1c30703c00c30303004cc1
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33cfbf3e300f03e0cfbcf2fcc8cf200fb33e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 110755577
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc0d0ccb332c304cc100c303c0307cc1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfb003330f33e33cbcf20cf8f3e
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 110827577
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc1f0f7c32f0040c100c3030c0f0cc1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33ef3c8c3ef0f8f3e
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 110835577
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330cf3ef3c833efcf8332f307c3d0304030c0c303c3304cf2
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 174731217
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330f33efcc833e3cfb332c034332330403003070c1f304f32
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 174747217
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230cb00d00cbc3233040c1c304c0100c3001f007cc1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc033cfbf3ef00fc3e0cfb03efcc803e30fb33e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 174755217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc3200cbcc1c037032c307c01030700100c00013004cc1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3000cf3efcf8c030cf8c3ef0f803e3ccbf32c0fb33e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 174771217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e330f30d03343320304cc100c0c300cc300d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 174811277
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cb03230c80fdf30703dc3f70c1f0040c1c00403030c0c0c3004cc1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3fcfb33e3cf8c03f0fb03e30fbf32ccc8f3200f833e
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 174811297
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c01f00400100c0c303033001
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c80fd3307cc1c0f70fd
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c838tll c838tlr
noncomputable def c838trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fb03e30fbf320ccb3323cc803e
noncomputable def c838trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f003ccf8f3efcf8c03
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838trl.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838trr.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 174811477
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd30cb03d3307cc103f7c010304c3c00c0c30c0070c1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3ef00cc3ef0f8f320ccb332fcc833e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 174811497
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd30cb03d3307cc103f7c010304c3c00c0c30c0070c1
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30ff3eccf8f3ef00cc3ef0f8f320ccb332fcc833e
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 174827217
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbcc1c0f4c3203070c100c3001f004cc1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf3efcfbc03f0f833e3ccbf3230fb33e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 174835217
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0f4c32f0cb0c13307c0100c30010307cc1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc030cfb33efcc8c3ef0f8f3e
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 174851217
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c33e330f3fdc3f43fd0cc8fc133043c13fc003033c03f0030703d
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 1454867217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f7c3d0cc8cc100c30300307cc1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccc3f30ccfe0cf8f3efcfbcfe
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 238723217
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0320ccb332c304cc100c0c010307cc1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33e00fb03e0cf8f3e
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 1582723217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30cf3e0cfb33efcf8f320ccb332330403003070c1f307f32
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 2862723217
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cb0320ccb0c13304c0100c00010307cc1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00cc03330cf3efcf833e00fb03eccf8003
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 4142723217
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc80320ccb332c304cc100c0c010307cc1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c03f003300ccc33cfbf3ec0f833eccf8003
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 7982747217
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8ccd03370cdf3370c13307c3000c0c300307cc1
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03cc03000f003330f33e3cfb03efcc803e0cfbf3e
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 7982771217
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c3320cf8cc30304cc100c0c300cc00cd
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 7982795217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0c0c0c3330c0cd0cc80c100c0c30330433e
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 7982827217
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8cfd03f70fdf3f70c13307c3000c0c300307cc1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03fc03000f003330f33e3cfbc3efcc8c3e0cfbf3e
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 7982851217
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc10f043f000c0c303cc00c1
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33cfc30cc833e330f00f
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 7982875217
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f033c3c30cf8cc3c03ccc103f433000c0c300304332
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 14382739217
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8332c33400d033403233040c1c30400100c0c303007cc1
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f300c003c00ccc33cf833eccf803e3ccbf32c0fbf3e
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14382747217
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80cdc334332c304cc100c0c300307cc1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003300ccc33cfbf3e00f833eccf8003
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 14382755217
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80cdc334332c304cc100c0c300307cc1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fcf3efcc833eccfbf3e
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 14382771217
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3040cc1ccfc33ff0003043f30cc3c00330000c330300ccc33cf0
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc30c30f30cc03f33f340332303340ccd30f34033e
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 14382779217
noncomputable def c859tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304f3010cc073301fcc07030130c073030000c0303000c07c301
noncomputable def c859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c8fc32330cbcc320f0cbc0cd030cb00cdcc30400cd303370c32
noncomputable def c859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c859tll c859tlr
noncomputable def c859trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3e00cfb3c3ef30f83c3e3f0f80c3ec30f8c33200ccb0332f0cc8cc3e
noncomputable def c859trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00fcc03ff030c30c3cc30cf303fcc0c330330cfbc33eccc0cc0c3
noncomputable def c859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c859trl c859trr
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c859t⟩
theorem c859tll_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tll.values = true := by
  decide +kernel
theorem c859tlr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tlr.values = true := by
  decide +kernel
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c859tll c859tlr (by decide +kernel) c859tll_closed c859tlr_closed
theorem c859trl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trl.values = true := by
  decide +kernel
theorem c859trr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859trr.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c859trl c859trr (by decide +kernel) c859trl_closed c859trr_closed
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 14382787217
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f3040cdc3370c100c0c300304cc1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcf8cc3f30f33e3ccbf320cf8f3e
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 14382795217
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f320cfb332c3343323cc8cc1f3040c100c0c30c3040cd
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fc30ccc3f30cf03fc0c3033cfbf3ecc0c0c3
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 14382819217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb0fd30f40fd0ccb0c13307c0100c0c300307cc1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f03fc00fc03330cf3efcf833e30fbc3eccf8003
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 14382827217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80fdc3f4332c304cc100c0c300307cc1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc33cfbf3e30f833eccf8003
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 14382835217
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f433203f70fd33f70c13307c3000c0c300307cc1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccc3f30f03fccf8f3e3ccbf320cfbf3e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 15662723217
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3200f8332ccc8f32c304cc100c0c010307cc1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc03330fcc3fcf80030cfb33e3cfb003
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 16942723217
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c320ccb332c304cc100c3c010307cc1
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc33cfbf3ef0f833eccf8003
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 20782771217
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fcfc30cf8cc3c0fc3cd3304fc13fc00300cc0cf00304332
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 20782795217
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc8cc10f04fc10fc0ff000c00f033c00c1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0cfc30c0c0c3330c03f
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 20782851217
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccc30cc833e3f0cfc133043c13fc003033c03f003043fd
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 20782875217
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33043c13f04ff000c0cf00fc00c1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcfc30cf8cc30f0f03f
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 23342731217
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330fcc33cfbcf20cfbf3e0ccbcc1f0340c100c30303304cf2
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 430731277
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c33203c833e0304cc100c30300c30c0d
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 430747277
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d00c8cc103070c1f30730c3c3300c00c000c0c30c01
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf3e0cfb33e300f0f200f8f320ccb33203cb03e
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 430811277
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300c00c3c300033c0c
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4c3d33f4cc130040c1c307cc1
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c874tll c874tlr
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330cf3e0cfb33efcf803e03cb0f23ccb0320ccb332fccb03e
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 430827277
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0c3330c3c30c0c00c000cc033c0c
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8c3d00c8cc1f0040c1c307cc1
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3c803ec0fbf320ccb3323cc80f2
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330ff3e0cfb33e3cf8c03
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 430835277
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f403233040c1c307cc13c3030ccc3300c00c000c3030c01
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300f33e3cfbc03c0fb0f200f8f320ccb33203c833e
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 430851277
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cf8c0303c80320cc803e3304c01030430c00c000c0330c3d
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 430731477
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f3c00c30300cf3f3c
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330c33e0cc8cf2f3c8f3e
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 430747477
noncomputable def c879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0cf333c3cf0c3c00c003cc0f3c3c
noncomputable def c879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc0dc0c8cc1f0040c1c307cc1
noncomputable def c879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c879tll c879tlr
noncomputable def c879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c803ec0fbf320ccb3323cc8cf2
noncomputable def c879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330ff3e0cfb33e3cf8c03
noncomputable def c879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c879trl c879trr
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879tll_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tll.values = true := by
  decide +kernel
theorem c879tlr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tlr.values = true := by
  decide +kernel
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c879tll c879tlr (by decide +kernel) c879tll_closed c879tlr_closed
theorem c879trl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trl.values = true := by
  decide +kernel
theorem c879trr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879trr.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c879trl c879trr (by decide +kernel) c879trl_closed c879trr_closed
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 430811477
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c13307c3c00c3c3030f033c
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f0f833ef00ccf2f3f7c320cc8c3e
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 430827477
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33ef00cc3e0cc8cf2f0fbc3d0304cc10cf003030f3c3cf007c32
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 430835477
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33ef00cc3e0cc8cf2f0fbc3d0304cc10cf003030f3c3cf007c32
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 430851477
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3f3c01030433c00c0c3cf0f0cfc
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33ef00cc3ef0c833233cbc3e
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 430731577
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c33e330c3323034f0d03c8cc10cf00c1c3c0030c0c3330cfc0fc1
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 430747577
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc34c032cc034f00dfc037300100307c03c000c0c03c00cf030c1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c30c3300fbc03e00cf8f0f2fc3c830f200cc8c0f2cc3c80cf2
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 494747217
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d00c830dc034c0dcc34cc1f3040c100c0c01c30400d
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf3e0cfb33e300f0f200f8f320ccb33203cb03e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 494811277
noncomputable def c887tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13333ccc3007cf000c0c3033c0c0c
noncomputable def c887tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdccf4f3dfcf703d3307cc100f433d
noncomputable def c887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c887tll c887tlr
noncomputable def c887trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbffd0ff73fd3ff7032
noncomputable def c887trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cf3ec0f833eccfbf3e
noncomputable def c887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c887trl c887trr
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tll_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tll.values = true := by
  decide +kernel
theorem c887tlr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tlr.values = true := by
  decide +kernel
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c887tll c887tlr (by decide +kernel) c887tll_closed c887tlr_closed
theorem c887trl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887trl.values = true := by
  decide +kernel
theorem c887trr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887trr.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c887trl c887trr (by decide +kernel) c887trl_closed c887trr_closed
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 494811477
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40c13304c3df0f0cfc00c3c3033c3c01
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fc3e0cfbc03f0c833233f7cfd0ff4c3e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 494827217
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cfbc0330f833233cbc3e0cf4c3df0f40c100c3c013307c32
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 1774867217
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0304cc13f070f000c3030ccc33f0
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330cfc3303c33e3cf433203c80fe
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 4462731217
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20cf8cc33304c0d00c30300304332
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 14702747217
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304cf000c0c30f0c3cf0
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8fcd0cc83cd03370cd33373cd
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c892tll c892tlr
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33fccff03ff30c03f30fcc0303fb0feccf803ec0f833e3cf8cc3
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 14702827217
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c100c3c3033c0cc1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0ffc03f0f833e33f8cc3
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 17262731217
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc0d0cc8cc100c30300307cc1
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccc30cf8f3efcfbcc3
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 23662731217
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc33f0c0f23c343320cf8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 750723237
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf8cc1f307c0c00c30300304332
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 750747257
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332f337cc13334c32c307c010307c0c00c3c30c004cc1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc333cfbf3ef0cfc3e0cfb03e3ccbf3230fb33e
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 750827257
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1330700100c3c30f033c01
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33ef0ccc3e30cbc320ccbc3e
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 750731277
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8ccd3307cc1f334c01030700c00c3c30f0330c1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cf03e0cfbf32ccc8f3200fb33e
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 750739277
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb00d3307cc13334c010307c0c00c3c3000070c1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3eccf8f3e30cc03ec0f8f320ccb332fcc833e
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 750747277
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f304ccdf3340c1c307c0c00c3c303004cc1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c33c0f833e3ccbf3200fb33e
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 750771277
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3030ccc3300c00c3c300033c0c
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334c0d3334cc130040c1c307cc1
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c902tll c902tlr
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e0cfb33efcf803e03cb0f23ccb0320ccb332fccb03e
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 750779277
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137da368d09e5f68da34279780768d004df48da342797d2368d004de3b52340137c6d48d000000000601137800018004de000103013780768d0
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9da91b3d00263b46cf4003c6d461104de3b51485e898003b3d000e000d844003da946110000000c8040005a9420100011b508040038ed4611
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2096883565057) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x528438200016a10e08009da36a659bd00000e0800000643829bd001da9340005236a4d00271b46cf413cc6d1b3d00011b529340005a36a4d
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98ed47b300271b51ecc13cc6d47ab0026000decc009da947b300276a2b2f9e898000793000001b2678000528c99e00016a3267813c8ed47ab
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2676838386078) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84975360829) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168da91b00768da83b52d4a46d11da36a440018000), (unpackWindows 6 3 5 0x13cbd13002609be6f40000), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2096883565057) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2676838386078) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84975360829) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 750787277
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f304ccdf3340c1c307c0c00c3c303004cc1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c33c0f833e3ccbf3200fb33e
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 750811277
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f304cfdf3f40c1c307c0c00c3c303004cc1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c33c0f833e3ccbf3200fb33e
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 750819277
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c833233f7cc1f0f7cfdc307c010307c0c00c3c303004cc1
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccf3efcfbc330cf8c3ef0f803e3ccbf32c0fb33e
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 750827277
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccbcfdf304cfdc0c80c1c307c0c00c3c303004cc1
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cc33eccfb03efcc803ef0f8f3e
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 750731297
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0cc8cc1f3040cdf0300c100c0c3000330c1
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc033c0cccf3ccf8f3e3ccbf320cfbf3e
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 750739297
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3370cd333700df30400d03370c130040c1f03003030c3c300004cc1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf3fcfb33e3cfb033c0fbf3200fb332c0c83323cc833e
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 750747297
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0ccb0cdf3040cd33340c1c307c3000c0c30f030cc1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccf803e3ccbf32c0f8f3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 750771297
noncomputable def c911tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c911tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330c30c33c30c0cc30030ccc030f00cfc033030c
noncomputable def c911tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c911tlll c911tllr
noncomputable def c911tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc13c307f0c10330430c1fcc3000c1c030730c1
noncomputable def c911tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccd30337c0cd03334fcc1f33043cc1cf307fcc1
noncomputable def c911tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c911tlrl c911tlrr
noncomputable def c911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c911tll c911tlr
noncomputable def c911trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8fccdf33343ccdcf337fccd
noncomputable def c911trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333e30cfbc33e0ccf8033ecccc8f332fcccb033e
noncomputable def c911trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c911trll c911trlr
noncomputable def c911trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3303cfc0f30c3cc00f3fccf8c033f00cf00f3
noncomputable def c911trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3ccccf3fc3cc0cf3c33cfccf3
noncomputable def c911trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c911trrl c911trrr
noncomputable def c911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c911trl c911trr
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c911t⟩
theorem c911tlll_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlll.values = true := by
  decide +kernel
theorem c911tllr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tllr.values = true := by
  decide +kernel
theorem c911tll_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c911tlll c911tllr (by decide +kernel) c911tlll_closed c911tllr_closed
theorem c911tlrl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlrl.values = true := by
  decide +kernel
theorem c911tlrr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlrr.values = true := by
  decide +kernel
theorem c911tlr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c911tlrl c911tlrr (by decide +kernel) c911tlrl_closed c911tlrr_closed
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c911tll c911tlr (by decide +kernel) c911tll_closed c911tlr_closed
theorem c911trll_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trll.values = true := by
  decide +kernel
theorem c911trlr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trlr.values = true := by
  decide +kernel
theorem c911trl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c911trll c911trlr (by decide +kernel) c911trll_closed c911trlr_closed
theorem c911trrl_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trrl.values = true := by
  decide +kernel
theorem c911trrr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trrr.values = true := by
  decide +kernel
theorem c911trr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c911trrl c911trrr (by decide +kernel) c911trrl_closed c911trrr_closed
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 2) c911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c911trl c911trr (by decide +kernel) c911trl_closed c911trr_closed
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 2) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 750779297
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaee2000e780158da789d8056389e2760158cf169d8000000006022a48000180056200014301588e789d8
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57601cf116b150003c25056201e18a4003e2d671100018b588040004f16201000e000dc44003cf16711
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x18b10e08000006438200016b10e080006278b55002b3c4f1140004f16b55000169e2d5400a8e78b6d
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b3c5a2ec00a80038bb002b8b5a2eeb15000048300016b3aa7800062cea9e002a3c3371815d80788b3
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 453278) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2922200133) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x189e2d3c0e7800f13c5b16b4f13c5a601cc0018000), (unpackWindows 5 3 5 0x2bb002a0ac6b150000), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 453278) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2922200133) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 750787297
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc103370cd03070c100c0c30f030cc1
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfb03333cf33e3ccbf320cf8f3e
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 750811297
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0300c100c0c3030330c1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3ec0cccf30cfb33eccc8f32fcc8f3e
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 750819297
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f7cc130f40fdc307c010307c3000c0c30f030cc1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c0ccf3efcfbc330cf8c3ef0f8f320ccb332fccb33e
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 750827297
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ccb0fdf3040fd33f40c1c307c3000c0c30f030cc1
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb033f0cc33eccf8c3e3ccbf32f0f8f3e
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 750723337
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333043320cfbc0c00c000c30300c1
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 750747357
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cbc0df304c0d33340c1c307c0c00c3c303004cc1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cf03e0cfbf32ccc8f3200fb33e
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 750827357
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cc130f7c0100c3c30f0300c1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33ef0ccc3ef3f7c320ccbc3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 750747377
noncomputable def c920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323337ccd0ccb0c13307c0c00c3c300307cc1
noncomputable def c920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc330cfb33ec0f8c3ef0f8f3e
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c920t⟩
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tl.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 1) c920tr.values = true := by
  decide +kernel
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 750827377
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cfc3e0cc8c3e0cf8cc133f7c0c00c3c300307cfd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 2030723397
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0cc833e33cc0c100c3030f030cc1
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 23790723397
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cf80fe33cccc100c3c0c0304332
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 25070723397
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3304ccc0304f0c00c0c0cf033f0c
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f0cfc3f30cf80f333cc03f
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 750747437
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc13337ccd03070c100c3c30f0f0cc1
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33e3ccbf32c0f8f3e
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 750827437
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccbc3e0cf8cc133f7c3c00c3c300307cfd
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 750747457
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304ccdf3340c1c307c3c00c3c30f004cc1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cc33eccf8c3efccb03ef0f8f3e
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 750827457
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3f0f833230f833e33f40c13307c3c00c3c30f007cfd
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 750731477
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ccd3307cc1f337c01030703c00c3c30f0f30c1
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3ef0cfc3e0cfbf32ccc8f3230fb33e
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 750739477
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8032c0c8ccdf30700df3370c1f0040c10004030f0c3c3c3004cc1
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcfb33e3cf8c33f0fb03e30fbf32ccc8f3200f833e
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 750747477
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccbccdf304ccdf0c80c1c307c3c00c3c30f004cc1
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cc33eccf8c3efccb03ef0f8f3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 750771477
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f037f3cf0040c1f0f033c00c3c3030f0f3c
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc3e0cfbc3333cbcf2f337c320cc8c3e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 750779477
noncomputable def c933tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804137da368d07a4e000080413780768d000000000601337800018004de0001230137d1568d0
noncomputable def c933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x276a2acf41378ed45257a66000ecf4003aad461100011b508040038003611000e3b51844003c6d4611
noncomputable def c933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44909057) c933tll c933tlr
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x271b51ecc0098ed47b30026ab51ecde998000793000001b26780005a8c99e0026000decc0005a843829bd20000e0800000643820001455a934009aad1b3d00271b46cf66f48076a4d000168da9366f4800499e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2565675837) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb46d455803b46d455a83b52368aad11da36a280018000), (unpackWindows 5 3 5 0x3d33002609be6f48000), c933t⟩
theorem c933tll_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tll.values = true := by
  decide +kernel
theorem c933tlr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tlr.values = true := by
  decide +kernel
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44909057) c933tll c933tlr (by decide +kernel) c933tll_closed c933tlr_closed
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2565675837) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 750787477
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323304ccdf337c0100c3c30f0f00c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 750811477
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30cfbc3330fbc320ccbc3e33f40c13307c3c00c3c30f007cfd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 750819477
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc33ef0ccc3ef0c8332f0f8cfd3307c3df004030f0c3c3c0307cfd
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 750827477
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30cfbc3330fbc320ccbc3e33f40c13307c3c00c3c30f007cfd
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 750731497
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cc8cc1f304ccdf0f00c100c3c30c0f30c1
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3ccf8f3e3ccbf320cfbf3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 750739497
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323337cc1c037ccdc304c010307c3c00c3c300004cc1
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc333cfbf3ef0cf03e0cfbf32ccc8f3200fb33e
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 750747497
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcc13337ccd03070c100c3c30f0f0cc1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3ccf8f3efccb03e0cfbf3e
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 750771497
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf30cc8ccdf33433e0304f3cfcf3c3c00c3c300cf0cc1
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 750779497
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b158003c25056201e18b4003b31671100013c588040038003711000f3c59c44158e2789d80000000c804158800058c000000006022b48000180056386627600003316201
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2acc5a2ec00acf168bb00018b3aa7ab158000483002a000e2ec000006438200018b10e080006198b55002acc4f11400acf13c45000189e2d54000006ea9e
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834353221) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313c619800f13c5998b4f1366263c300018000), (unpackWindows 4 3 5 0x2a0ac6b158000), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 2) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834353221) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 750787497
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f334cc13337c3c00c3c300304332
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 750811497
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfcfd0cc833e0304cc100c3c30f0f0cfd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 750819497
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30cfbc3330fbcfd0ccbc3ef0f40c13307c3c00c3c30f004cfd
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 750827497
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccbc3e0cf8cc133f7c3c00c3c300307cfd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 750723537
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33e33ccfc133043c10ccbffc0ff0ffc33f00300fc3c3cf3f00c1
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 750747557
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc13337ccd03070c100c3c30f0f0cc1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3e30cccf30cfb33e3ccbf32c0f8f3e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 750827557
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccbc3e0cf8cc133f7c3c00c3c300307cfd
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 2030723577
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf333f8f3efcfbcfe0cc8cc1f307c3c00c3030030433e
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 23790723577
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cf8cfe33cccc100c3c3c0304332
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part136
