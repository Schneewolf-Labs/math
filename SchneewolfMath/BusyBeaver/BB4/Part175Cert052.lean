import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c4790M : Machine 4 := unpackMachine4 25187357297
noncomputable def c4790tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eda000e7b4002800048e000a000e6976dddeb7c540000000ca04fb680039eddb7639df1536dd800384c01f639df1536dd800018000000000600054800018001f6000e13007ddeb7c54
noncomputable def c4790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5eb73833ee0000163dbb6d6f5df66edb3bd77d8fb6d6f5df6000039bce0cfb68073df66eda01cf7d8003cef5dde6eda00036b80038073dbe000f5bd7778fb6cef5df6
noncomputable def c4790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079781625262) c4790tll c4790tlr
noncomputable def c4790trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfbc0073edf6ef001cfb7c07d800b6c301f75bd6edf6ddd6f5bb7db76002db0f6dd8073bb701f73bd6edc00056f5b9f000001cde5c0004ef5b9f01f601ceedf6ddcef5bb7
noncomputable def c4790trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfb6deb7aef6edb7adebbdbb68e77aef000e39debbcfb68e77aef000f7adebbf6dd8e7d6e301f77af5b8dbbc56f5edf6ef13bd7b7cfbc56f5edf01f639f5b8f6dddebd6e3
noncomputable def c4790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081340813023) c4790trl c4790trr
noncomputable def c4790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904817997199) c4790tl c4790tr
noncomputable def c4790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adc73bd6f59dea01cc0018000), (unpackWindows 7 3 5 0x1b6ec07db76d3eda001c0028000), c4790t⟩
theorem c4790tll_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tll.values = true := by
  decide +kernel
theorem c4790tlr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tlr.values = true := by
  decide +kernel
theorem c4790tl_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079781625262) c4790tll c4790tlr (by decide +kernel) c4790tll_closed c4790tlr_closed
theorem c4790trl_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790trl.values = true := by
  decide +kernel
theorem c4790trr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790trr.values = true := by
  decide +kernel
theorem c4790tr_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081340813023) c4790trl c4790trr (by decide +kernel) c4790trl_closed c4790trr_closed
theorem c4790t_closed : every (GhostNGram.checkLocal c4790M c4790S 2) c4790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904817997199) c4790tl c4790tr (by decide +kernel) c4790tl_closed c4790tr_closed
noncomputable def c4790 : VerifiedNonhalting4 := ⟨c4790M,
  GhostNGram.check_neverHalts c4790M c4790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4790t_closed)⟩
noncomputable def c4791M : Machine 4 := unpackMachine4 25187357457
noncomputable def c4791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fdffff7f03d0c3f7f0fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff0cff83ffe03fcc33ff
noncomputable def c4791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4791tl c4791tr
noncomputable def c4791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4791t⟩
theorem c4791tl_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791tl.values = true := by
  decide +kernel
theorem c4791tr_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791tr.values = true := by
  decide +kernel
theorem c4791t_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4791tl c4791tr (by decide +kernel) c4791tl_closed c4791tr_closed
noncomputable def c4791 : VerifiedNonhalting4 := ⟨c4791M,
  GhostNGram.check_neverHalts c4791M c4791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4791t_closed)⟩
noncomputable def c4792M : Machine 4 := unpackMachine4 25187357477
noncomputable def c4792tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0737c8e2bbcc01f2b9aef3337cae6bbcc01f2000df1337c80037c4000000006000548000180cbd2000060007c8e2bbcc
noncomputable def c4792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6f35cf2baf9b8071cae3e6f15cf2baf9bc573cae3e5e000123af97800048e3e5e000e296f9780038a5000a0001238f9b8071cae
noncomputable def c4792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103141) c4792tll c4792tlr
noncomputable def c4792trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf201c56fc0004573a9f000135cea7c07c80715bf000038b4e0c0002e75383000e01c72d8003c573cd6000f35cf3580000071697
noncomputable def c4792trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bae6b9e7be6e38ae79c003ae6b9e73e6eb9ae79c0038e2b9e7cdf315cd77c07ccd735dfcdf335cd77cf9b8e2b9e7
noncomputable def c4792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33493038559) c4792trl c4792trr
noncomputable def c4792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638334638) c4792tl c4792tr
noncomputable def c4792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x135ce2b980715cd638ac0018000), (unpackWindows 9 3 5 0x66f901f37cdcf9bdf2f3e5e001c0028000), c4792t⟩
theorem c4792tll_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tll.values = true := by
  decide +kernel
theorem c4792tlr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tlr.values = true := by
  decide +kernel
theorem c4792tl_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103141) c4792tll c4792tlr (by decide +kernel) c4792tll_closed c4792tlr_closed
theorem c4792trl_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792trl.values = true := by
  decide +kernel
theorem c4792trr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792trr.values = true := by
  decide +kernel
theorem c4792tr_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33493038559) c4792trl c4792trr (by decide +kernel) c4792trl_closed c4792trr_closed
theorem c4792t_closed : every (GhostNGram.checkLocal c4792M c4792S 2) c4792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638334638) c4792tl c4792tr (by decide +kernel) c4792tl_closed c4792tr_closed
noncomputable def c4792 : VerifiedNonhalting4 := ⟨c4792M,
  GhostNGram.check_neverHalts c4792M c4792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4792t_closed)⟩
noncomputable def c4793M : Machine 4 := unpackMachine4 25187357497
noncomputable def c4793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe03fcc30fd0c0f833fe3cff0fffc000c0f0303c3f000f1
noncomputable def c4793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c4793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c4793tl c4793tr
noncomputable def c4793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4793t⟩
theorem c4793tl_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793tl.values = true := by
  decide +kernel
theorem c4793tr_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793tr.values = true := by
  decide +kernel
theorem c4793t_closed : every (GhostNGram.checkLocal c4793M c4793S 2) c4793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c4793tl c4793tr (by decide +kernel) c4793tl_closed c4793tr_closed
noncomputable def c4793 : VerifiedNonhalting4 := ⟨c4793M,
  GhostNGram.check_neverHalts c4793M c4793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4793t_closed)⟩
noncomputable def c4794M : Machine 4 := unpackMachine4 25379357257
noncomputable def c4794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd303f7c0fd03fc4ffcc003c7c03d03f3033cc3cf300ff0000c0f0303c3303fcc
noncomputable def c4794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ffccfff33cfccf0f30cfcc0ff30cffbcffd0c0f80ffd30ff7c3fd33ff43ffe
noncomputable def c4794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4794tl c4794tr
noncomputable def c4794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4794t⟩
theorem c4794tl_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tl.values = true := by
  decide +kernel
theorem c4794tr_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tr.values = true := by
  decide +kernel
theorem c4794t_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4794tl c4794tr (by decide +kernel) c4794tl_closed c4794tr_closed
noncomputable def c4794 : VerifiedNonhalting4 := ⟨c4794M,
  GhostNGram.check_neverHalts c4794M c4794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4794t_closed)⟩
noncomputable def c4795M : Machine 4 := unpackMachine4 25379357277
noncomputable def c4795tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x34e32812a6839ae1900000003281a42039ae17134c800374c842039ae1713480e6b85c842e000dd300004da7180015239b6872ee48000180000000006000548000180cb92000060290b800374c
noncomputable def c4795tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x134c80735bb842e01cd6ee90b80735bb000039b4e0d3480073bae2a6801cf2d80000073697842001ceeba997000048e000b369d238002800048e85dc000e69699700039a585dc000123a9080073bae
noncomputable def c4795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103397) c4795tl c4795tr
noncomputable def c4795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731cdb369c0018000), (unpackWindows 12 3 5 0x4d33485e10b95344d214842108532e85dc02a40028000), c4795t⟩
theorem c4795tl_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795tl.values = true := by
  decide +kernel
theorem c4795tr_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795tr.values = true := by
  decide +kernel
theorem c4795t_closed : every (GhostNGram.checkLocal c4795M c4795S 2) c4795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103397) c4795tl c4795tr (by decide +kernel) c4795tl_closed c4795tr_closed
noncomputable def c4795 : VerifiedNonhalting4 := ⟨c4795M,
  GhostNGram.check_neverHalts c4795M c4795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4795t_closed)⟩
noncomputable def c4796M : Machine 4 := unpackMachine4 25379357357
noncomputable def c4796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c4796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe3ff83f33ff4c3e30f4f3d33f4f3e
noncomputable def c4796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4796tl c4796tr
noncomputable def c4796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4796t⟩
theorem c4796tl_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tl.values = true := by
  decide +kernel
theorem c4796tr_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796tr.values = true := by
  decide +kernel
theorem c4796t_closed : every (GhostNGram.checkLocal c4796M c4796S 1) c4796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4796tl c4796tr (by decide +kernel) c4796tl_closed c4796tr_closed
noncomputable def c4796 : VerifiedNonhalting4 := ⟨c4796M,
  GhostNGram.check_neverHalts c4796M c4796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4796t_closed)⟩
noncomputable def c4797M : Machine 4 := unpackMachine4 25379357377
noncomputable def c4797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f033cccff303f000c3c30f3c3ff0
noncomputable def c4797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fccf3e33f4ffd30f8cfe
noncomputable def c4797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4797tl c4797tr
noncomputable def c4797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4797t⟩
theorem c4797tl_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797tl.values = true := by
  decide +kernel
theorem c4797tr_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797tr.values = true := by
  decide +kernel
theorem c4797t_closed : every (GhostNGram.checkLocal c4797M c4797S 1) c4797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4797tl c4797tr (by decide +kernel) c4797tl_closed c4797tr_closed
noncomputable def c4797 : VerifiedNonhalting4 := ⟨c4797M,
  GhostNGram.check_neverHalts c4797M c4797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4797t_closed)⟩
noncomputable def c4798M : Machine 4 := unpackMachine4 25379357457
noncomputable def c4798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f7f3fd03fc7f03d0c3f4f3fc3fff00ff0000c0f0303c3f000f1
noncomputable def c4798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff03fccf0ff0c0f833fe0fff803ff
noncomputable def c4798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4798tl c4798tr
noncomputable def c4798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4798t⟩
theorem c4798tl_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798tl.values = true := by
  decide +kernel
theorem c4798tr_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798tr.values = true := by
  decide +kernel
theorem c4798t_closed : every (GhostNGram.checkLocal c4798M c4798S 2) c4798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4798tl c4798tr (by decide +kernel) c4798tl_closed c4798tr_closed
noncomputable def c4798 : VerifiedNonhalting4 := ⟨c4798M,
  GhostNGram.check_neverHalts c4798M c4798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4798t_closed)⟩
noncomputable def c4799M : Machine 4 := unpackMachine4 25379357477
noncomputable def c4799tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdf238aef3135cae6bbcc4d72000df1337c80037c44d7238aef300004da7180015238b6a732f480001800000000060005480001800001169c600054ae6da9c
noncomputable def c4799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6e01c72baf9b8071caebe5e0001238002c5a748e000b369d23af9780038a5000a000123800280038a50000000ca0400034e3281ae5e000e296b97800048e
noncomputable def c4799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538162203596) c4799tll c4799tlr
noncomputable def c4799trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab9ae69d35c80715bf0000b9b4e0c0000071697000135cda5ca9ac573cb62a6b35cf2daf9bcd73caebe6f15cf2bab9bcd73cae2a6a01c72d80000e2d383
noncomputable def c4799trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6eb9ae79ef9bae6b9e7ae6e38ae79ef9b8e2b9e72a6ab9ae79d35ccd735dfcdf335cd77d35cc5735df015315cd75c054cd735d7cdf315cd77ca9a8e2b9e7
noncomputable def c4799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113992127) c4799trl c4799trr
noncomputable def c4799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996752039086) c4799tl c4799tr
noncomputable def c4799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135ce2b980715cda38b57358e2b9b4f169c0018000), (unpackWindows 10 3 5 0x337ca6b9be6f5cdca9adf2fae5e02a40028000), c4799t⟩
theorem c4799tll_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tll.values = true := by
  decide +kernel
theorem c4799tlr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tlr.values = true := by
  decide +kernel
theorem c4799tl_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538162203596) c4799tll c4799tlr (by decide +kernel) c4799tll_closed c4799tlr_closed
theorem c4799trl_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799trl.values = true := by
  decide +kernel
theorem c4799trr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799trr.values = true := by
  decide +kernel
theorem c4799tr_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113992127) c4799trl c4799trr (by decide +kernel) c4799trl_closed c4799trr_closed
theorem c4799t_closed : every (GhostNGram.checkLocal c4799M c4799S 2) c4799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996752039086) c4799tl c4799tr (by decide +kernel) c4799tl_closed c4799tr_closed
noncomputable def c4799 : VerifiedNonhalting4 := ⟨c4799M,
  GhostNGram.check_neverHalts c4799M c4799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4799t_closed)⟩
noncomputable def c4800M : Machine 4 := unpackMachine4 25379357577
noncomputable def c4800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff33f8cfd30f8ffe03c7cfcfff03f000c3c30f0f03f1
noncomputable def c4800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4800t⟩
theorem c4800t_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800t.values = true := by
  decide +kernel
noncomputable def c4800 : VerifiedNonhalting4 := ⟨c4800M,
  GhostNGram.check_neverHalts c4800M c4800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4800t_closed)⟩
noncomputable def c4801M : Machine 4 := unpackMachine4 25443357257
noncomputable def c4801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdf0ff40ff1f00f7c0fd3cf30ffcc000c0f0303c33000f1
noncomputable def c4801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffcf3f303fccfff30cff83ffef3ff43ffd0c0f8f0f3
noncomputable def c4801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c4801tl c4801tr
noncomputable def c4801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4801t⟩
theorem c4801tl_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801tl.values = true := by
  decide +kernel
theorem c4801tr_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801tr.values = true := by
  decide +kernel
theorem c4801t_closed : every (GhostNGram.checkLocal c4801M c4801S 2) c4801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c4801tl c4801tr (by decide +kernel) c4801tl_closed c4801tr_closed
noncomputable def c4801 : VerifiedNonhalting4 := ⟨c4801M,
  GhostNGram.check_neverHalts c4801M c4801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4801t_closed)⟩
noncomputable def c4802M : Machine 4 := unpackMachine4 25443357457
noncomputable def c4802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fdfcff40ff1fc0f430fd3cff0fffc000c0f0303c3f000f1
noncomputable def c4802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff03fccf0ff0c0f833fe0fff803ff
noncomputable def c4802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4802tl c4802tr
noncomputable def c4802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4802t⟩
theorem c4802tl_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802tl.values = true := by
  decide +kernel
theorem c4802tr_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802tr.values = true := by
  decide +kernel
theorem c4802t_closed : every (GhostNGram.checkLocal c4802M c4802S 2) c4802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4802tl c4802tr (by decide +kernel) c4802tl_closed c4802tr_closed
noncomputable def c4802 : VerifiedNonhalting4 := ⟨c4802M,
  GhostNGram.check_neverHalts c4802M c4802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4802t_closed)⟩
noncomputable def c4803M : Machine 4 := unpackMachine4 25507677217
noncomputable def c4803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c4803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4803t⟩
theorem c4803t_closed : every (GhostNGram.checkLocal c4803M c4803S 1) c4803t.values = true := by
  decide +kernel
noncomputable def c4803 : VerifiedNonhalting4 := ⟨c4803M,
  GhostNGram.check_neverHalts c4803M c4803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4803t_closed)⟩
noncomputable def c4804M : Machine 4 := unpackMachine4 25507997217
noncomputable def c4804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30f83f303fccfd00c3c3003c43c2
noncomputable def c4804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4804t⟩
theorem c4804t_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804t.values = true := by
  decide +kernel
noncomputable def c4804 : VerifiedNonhalting4 := ⟨c4804M,
  GhostNGram.check_neverHalts c4804M c4804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4804t_closed)⟩
noncomputable def c4805M : Machine 4 := unpackMachine4 25508317217
noncomputable def c4805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff30f8ffd0f08f3e03c7cf0ffc033000c3c30fcc0cfd
noncomputable def c4805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4805t⟩
theorem c4805t_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805t.values = true := by
  decide +kernel
noncomputable def c4805 : VerifiedNonhalting4 := ⟨c4805M,
  GhostNGram.check_neverHalts c4805M c4805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4805t_closed)⟩
noncomputable def c4806M : Machine 4 := unpackMachine4 25508477217
noncomputable def c4806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cc40f10cf7cf000c3c30fcc3ff0
noncomputable def c4806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0f30fccc3e33083c23f08f3e
noncomputable def c4806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4806tl c4806tr
noncomputable def c4806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4806t⟩
theorem c4806tl_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tl.values = true := by
  decide +kernel
theorem c4806tr_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tr.values = true := by
  decide +kernel
theorem c4806t_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4806tl c4806tr (by decide +kernel) c4806tl_closed c4806tr_closed
noncomputable def c4806 : VerifiedNonhalting4 := ⟨c4806M,
  GhostNGram.check_neverHalts c4806M c4806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4806t_closed)⟩
noncomputable def c4807M : Machine 4 := unpackMachine4 25508637217
noncomputable def c4807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cf83f30f080020c08c3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4807t⟩
theorem c4807t_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807t.values = true := by
  decide +kernel
noncomputable def c4807 : VerifiedNonhalting4 := ⟨c4807M,
  GhostNGram.check_neverHalts c4807M c4807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4807t_closed)⟩
noncomputable def c4808M : Machine 4 := unpackMachine4 25508797217
noncomputable def c4808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ccc3f330f80c20f08f3e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c4808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4808t⟩
theorem c4808t_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808t.values = true := by
  decide +kernel
noncomputable def c4808 : VerifiedNonhalting4 := ⟨c4808M,
  GhostNGram.check_neverHalts c4808M c4808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4808t_closed)⟩
noncomputable def c4809M : Machine 4 := unpackMachine4 25509277217
noncomputable def c4809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e0fcccfd00c3c3003c4ffd
noncomputable def c4809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4809t⟩
theorem c4809t_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809t.values = true := by
  decide +kernel
noncomputable def c4809 : VerifiedNonhalting4 := ⟨c4809M,
  GhostNGram.check_neverHalts c4809M c4809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4809t_closed)⟩
noncomputable def c4810M : Machine 4 := unpackMachine4 25509597217
noncomputable def c4810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff33f43f200c3c3003c4c3e
noncomputable def c4810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4810t⟩
theorem c4810t_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810t.values = true := by
  decide +kernel
noncomputable def c4810 : VerifiedNonhalting4 := ⟨c4810M,
  GhostNGram.check_neverHalts c4810M c4810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4810t_closed)⟩
noncomputable def c4811M : Machine 4 := unpackMachine4 25510237217
noncomputable def c4811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4811t⟩
theorem c4811t_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811t.values = true := by
  decide +kernel
noncomputable def c4811 : VerifiedNonhalting4 := ⟨c4811M,
  GhostNGram.check_neverHalts c4811M c4811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4811t_closed)⟩
noncomputable def c4812M : Machine 4 := unpackMachine4 25510397217
noncomputable def c4812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e0fcccfd00c3c3003c43f2
noncomputable def c4812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4812t⟩
theorem c4812t_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812t.values = true := by
  decide +kernel
noncomputable def c4812 : VerifiedNonhalting4 := ⟨c4812M,
  GhostNGram.check_neverHalts c4812M c4812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
