import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c800M : Machine 4 := unpackMachine4 485119277
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ccfc33300c0cc33330ccf3c333f0000c33030cc3c33ff0
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d33cf400f100cf4c33dccf333fcccc3303ccccf3300331
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03e30cf803f230fc8cff2303c80cf230ff4cffd300c8ccf2
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0f3cc30cf0f33c333ff80cc3303f8ccfe30ff83cc3
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 549119277
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c0fc3300f80f3200fc80f3e303f430cc003c433f0000c330300ffc00ffd
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 741119277
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03ecfc8ff2ffc83f3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 869119277
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0f8cfecfc8ff2ffcbcfe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 1061119277
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc03f2300f803fe03f3000f1000c330300c330c0fd
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 1125119277
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd03ff400f10ff333fcc03fc730cc0cf33300c000c330300c33333cc
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fccc0fe30ff80ff2300c803f2300f8cffe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 1189119277
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc80fd03c70f1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff83f3cfcc3fecffb03e3fcbff2c3f8ffe
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 104199277
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300303fb0feffcb3f23fcb03e30340f1c3c7ccc00c0ccc30c43f2
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 296199277
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0fe000f03e3fcbff203f83f2c3c4c0d30c40303333ccc03c73f2
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 488199277
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034c3100c0cccf333c31
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c3f8cfef3fb03ecfc8ff2ffc80fe
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 808199277
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303303fb0feffcb3f23fcb03e30340f1c3c7ccc00c0ccc30c43f2
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 936199277
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f13034c3100c0cccf3300f1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cc0fe3fcbff2c0fb0fe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1320239277
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03f0fe003f03e3fcbff203f83f2c3c4c0d30c40303333ccc03c73f2
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 15400239277
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0fe00ff03e3fcbff203f83f2c3c4c0d30c40303333ccc03c73f2
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 21800239277
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03430cd033c43cf1cf3c400f10c3c43ccc000c030cccc0c730f1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc03fe30ff8c03f300f8c33e0f3373ccd00fc8c0fe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 296279277
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f130f4c3100c0cccf3300f1
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00c0fe3fcbff2c0fb0fe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 488279277
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c0fec3fbff2cfc8ff2c0fbc3dc3c4c3d30c40303333ccc03c43f2
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 552279277
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f130f7c3d30c7c3100c0cccf3300f1
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0fe33fbcfe30fbc3e3fcbff2c0f80fe
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 808279277
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f4c3100c0cccf333c31
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3f8cfef3fb03ecfc8ff2ffc80fe
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 936279277
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0feffcb3f23fcb03e30f40f1c3c7ccc00c0ccc30c43f2
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 1064279277
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0feffcb3f23fcb03e30f40f1c3c7ccc00c0ccc30c43f2
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 1192279277
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c3df0f4c3100c0cccf3300f1
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f80fe3fcbff2c0fb0fe
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 3880319277
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f130f4c3100c0cccf3300f1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0fe033f03e3fcbff200f80fe
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 15400319277
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0fe03ff03e3fcbff203f83f2c3c4c3d30c40303333ccc03c73f2
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 16680319277
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff230f7c3d0fcbc3103c7ccc00c0ccc30c70f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe03ff0ff03fb0fec0f8c3ef0f8cfe
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 21800319277
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fdccff7303d03fc43ff1cc3f73031003c433cc000c030cc0ff3033f1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff33ff8c0ff30ffcc0fe30ff80ff2cfff403f2300f80ffe
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 23080319277
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0fe03ff03e3fcbff203f83f2c3c4c3d30c40303333ccc03c73f2
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 2603399277
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03c70f10334cccf333c3000c0c303030031
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cff2ffcb03ec3c83f2c0c8c3203cb3f2
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 15403399277
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f13337ccdf330c3100c3c3033300f1
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3fbff20fcb3f23fcb03e
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 1323439277
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcccfc0cccf3330f000c3c3003c03f0
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ffc4ccdf3373f103c70f10fc4ff1
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30fbc3ec3fbff20fcb3f23fcb03e
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fffe0ffb3fe3ff830f
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 2603439277
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337ccc00c3c3033300f1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f03ecfc8ff2ffc830f
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 15403439277
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f230c8ccdf337c3233c40f1c3c4ccc00c3c30f333cf1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccffcfe0ffbc3effcb03e33fb3fe
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 2603479277
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c70f103f4cccf333c3000c0c30f033031
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cff2ffcb03ef3c83f2c0c8c3233cb3f2
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 15403479277
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133f7cfdf333c3100c3c3033300f1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f8cfef3fbff20fcb3f23fcb03e
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 1323519277
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc330ccc00c3c300333ccc
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffc803e0fcb3f23fcb03e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 3883519277
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80fe3fcbff2c0fb0fe
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 9003519277
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f31fc3300f310fcc430cc000c0f0300fc3330cc
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc80cf200fcb30fdffcc400f10c3f73032
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f8ff3effcf83f3efcfc8c03ef00fb3f3e
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cfcfef33f83cfecf3fbfcfe
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 14123519277
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03ecfc8ff2ffc83ff
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 15403519277
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7ccc00c3c3033300f1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03ecfc8ff2ffc83ff
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 16683519277
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0f8cfe3fcbff2c0fbcfe
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 21803519277
noncomputable def c840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b379be6f16afd8e79bc5dc7639e6f1400ae6f9bbd000e39e56c4003e6f95b13b3639e6f14ec4800399d0000000ca0400066f9281000e000d8500000000180624e00006022938000180000f9be5853714800399d
noncomputable def c840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xabf639e637b71d80038ce3b3639e637800ae6f97ae00017caea7800a8e797aeabf6000e33a3b8800048e01d80001239fb8800048e00000194e0b71de6f9bc53b120000e0b714800038200017c94e080004f2ba9e
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2954374388677) c840tll c840tlr
noncomputable def c840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7ee37cdf798157df37de666e37cdf79a3b8cf37de666e33cdf799fb8cf37de601d97cdf7980764f37de67ee201cf79a3b88073de6055e01cf798ecde6f98deabf79be637b71de6f98de66e201cf798157cf37de6
noncomputable def c840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23b8df37cef66e37cdf3bdfb8df37cef01d97cdf3bdfb8cf37cef8ee33cdf3bc157df37cef055f3cdf3bc0005f37cd701d93cdf3bdfb88073ca701d801cf29d9b88073ca78ee201cf29d9b8cf37cef
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454807870950) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787505244382) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be473cdf379e6e01cc0018000), (unpackWindows 13 3 5 0x6e3babf6766c00ac7717ee2cdc415780ecdc5276240038000), c840t⟩
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tll.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlr.values = true := by
  decide +kernel
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2954374388677) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trl.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trr.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454807870950) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787505244382) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 23083519277
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f230c8cfdf3f7c3203c4fccff30ccc00c3c30f3330f1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcffefffb3ff0ff8cfef3fbc3ec0f8c3ec3fb3fe
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 3950567277
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3feffcb03e0ff8ffe
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 5230567277
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03c03cccf3ffbffec0f83fecff8003
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 16750567277
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f00ccffcff8ffec0fbc3e0ffbffe
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 18030567277
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff3ffbffec0f83fecff8c03
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 20590567277
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233c7cf103c4fccff330f10f30cccf3300cc00c3030c3333cc
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff300cffefff8c3f0ff80fec3f803e3fcbff2c0fb3fe
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 23150567277
noncomputable def c847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c0333ff3feffcb03e0ff8ffe
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c847t⟩
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tl.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 1) c847tr.values = true := by
  decide +kernel
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 24430567277
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fccc330ccc00c30300333ccc
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3fcbff200f83f2c3c4cf1f3c73f2
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300c3c3cf0cffec3f83fecffbffe
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fc0ffc3ffcff
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 174575277
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33703103c70f1f030ccc00c0c300033ccc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ef3c83f200cb03233cb3f2
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 174583277
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x340cdc0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 174591277
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd3333ccc00c0c30f033031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ffc803ec0fb3f233cbcf20fc8ff2
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 174631277
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33323cf37c0320cf34c0cdf033733cd300c4f00c0c330f0f0000c33030fc3c000f1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0cf3c3cc00c3f3ecfcf833c333cf8c03e03cfb30f23ccc830f200fcbcf3e
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 174639277
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c80f1c3c40cd3333ccc00c0c30f033031
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0cc030c0f3033fcbff2f3c83f2cfcb03e
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 174655277
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703103c70f1f030ccc00c0c303033ccc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c0c8cf2f3cb3f2
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 174671277
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3333ccc00c0c30f033031
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03e30f8c03cfc8ff233cbcf20fcbff2
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 174711277
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4ccc00c0c30f033ccc
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c0c8cf2f3cb3f2
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 174719277
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0c80f1c3c40fd3333ccc00c0c30f033031
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0cc030f0f3c33fcbff2f3c83f2cfcb03e
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 238575277
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c4ccc00c0c300033ccc
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f200cb0320fc8ff2
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 238583277
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 238591277
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0f8ff20fcb3f2ffcb0cdc3c40cdf33003030c0ccc03c7032
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 238615277
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10c3303ccc003c43330000c3303000cc33330
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc330cfb3003cc30c03f203334cccd300c8c03e
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 238639277
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03ffcb03e0fcb3f23fc8c03
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 238655277
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300fff2c0fb3f2c0c83f23fc80fd03c70f1333003030c0c0cf3330fd
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 238671277
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e300fff20fcb3f23fcb03e
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 238711277
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03ffcb03ecfcb0320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 302567277
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300f03e3fcbff2000f0f10fcbccc00c0ccc03c73f2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 430575277
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ccc03c700c00c0c300030ccc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3340320fc8ff2
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 430583277
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10037ccc00c40f1c030c0c00c0c300030ccc
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff203cb0f2c334032c0c83f2
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 430591277
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3300f1c3c700c00c0c300030ccc
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff200c83f2cfcbff2
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 430639277
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x51032810001473687616cd1cd9d0000e3a39b00003ce8e6c00000000ca04003d10381401e00022cb000036881800000000060216c8000180000e000e050078369ab2c
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e001d1d6c078367475b3c16000100c00039b44033c16e6d348c078368858e3c2c000328800020653823c2ce6ce994000006538201e00001638f0b39b4cea
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033744956005) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd9d1cda007473673a3874751cd6d11440c0018000), (unpackWindows 4 3 5 0x3c2c03c00038000), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033744956005) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 430655277
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c700c00c0c300030c0c
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c3f4032c0cb3f2
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 430671277
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f4cccf3300f1c030c0c00c0c300033c0c
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03e30f8c03cfc8ff200cb0320fcbff2
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 430711277
noncomputable def c873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ccc03c700c00c0c300030ccc
noncomputable def c873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3f40320fc8ff2
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tl.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 1) c873tr.values = true := by
  decide +kernel
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 430719277
noncomputable def c874tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb664daeacb00038eae6c0b6640022cb2d990ebab2c01e0daeacb00038003814000f540e05256c80001800000000060216c80001800000daa06000780008b2c
noncomputable def c874tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55cda9d3c2c000eb9656cd5cd9540000000ca04000550328195b2dab9b2256c800395485b23ab9b2256c8eae6c885b2dab9b2216cd5cd954
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996861632) c874tll c874tlr
noncomputable def c874trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb664dab96db32b0075cea3c2c000328b32b0000ca2b6643ab96d8078000058eb664000163800000653823c2d5736b9732b55cdae500008194e0807836a858e
noncomputable def c874trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7839b575bb664e6d5d6f325b9b5d3b01e001d5d6ed99007575b0000e6d500cf05b9b5d23ccace6d73a8f058000403cc96000100f3258075d3b
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033805454570) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3516236053221) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x39b500eadab875755cd6d51540c0018000), (unpackWindows 8 3 5 0x95b30b6732b1e16b66403c00038000), c874t⟩
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  decide +kernel
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  decide +kernel
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996861632) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  decide +kernel
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033805454570) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3516236053221) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 494575277
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300cff20fcb3f2ffcb0f10037ccc00c0ccc03c700d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 494583277
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400d3333ccc00c0c303030031
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ec3c83f2c33703203cb3f2
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 494591277
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc037ccc00c0c3033300f1
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8ff200c83f2cfcbff2
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 494615277
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303400f1033c4c00d00cc030cc000c030300f0c03ccc
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30f3c03ccc0f30c3330f8c33e0033403f2300fb3003
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 2) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 494631277
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334c30d0c334c00d0f33000f100c343ff00f3c033f03ccc000303c0c033300c3c030cc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30f30c30f30f300300cf8c33e0c30c03f200cc80f32030c803cd03f3430320f0c8c03e
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 2) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 2) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 494639277
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03030ccccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccd30f34c30d33c34c0cd300340c0d000c400f100034cc0d
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c880tll c880tlr
noncomputable def c880trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e0000cc03e330f8c33e33cc800f2300c8cc3230cc803f2
noncomputable def c880trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c3cff0f3f03cc30f3cc30cc0f3303cc00c3c03cf00c3f03
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trl.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trr.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 494655277
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4ccc00c0c303033ccc
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f2c3f70320fc8ff2
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 494671277
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f403dc0f4c3df3300f100c3c3033330f1
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03ef0f8c03cfc8ff230cbc320fcbff2
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 494679277
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e300cff20fcb3f2ffcb0f100f7ccc00c0ccc03c703d
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 494711277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403df030ccc00c0c303033ccc
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 494719277
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0fc333f0c0c330330c000c33030cc033330c
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf4c33d03cf4c03dcf3300331003c4033d
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8c3f2300f8ccf2300c8c0f2033c803f2
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0f3cc30cf0c0cc3cc00c30c3cc30c3cc3
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 2) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 2) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 558567277
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c033fcbff200fb0f10fcbccc00c0ccc03c73f2
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 1902567277
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f03e3fcbff2300f0f10fcbccc00c0ccc03c73f2
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 5742567277
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc03000f003300c00f
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 12142567277
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0cccf3330f1
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc03000f003300c00f
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 15982567277
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cccf3300f1
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f33fbcfec0f80fec3f8c03
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 18542567277
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff03e3fcbff2300f0f10fcbccc00c0ccc03c73f2
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 24942567277
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f10fcb3f23f33fcc00c0cccf3300f1
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303000f003ccfb0fecff8c03
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fffc300ff03f0f0f3c3c30ccc3f30cfc3
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffccfcf3ffcfccff
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 750575277
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff2c0f83f23337ccd00cb3f2
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 750583277
noncomputable def c894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cf3f23fcbff203cb0f23337ccdc0c83f2
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c894t⟩
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  decide +kernel
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 750591277
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c333fc83f2cfcbff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 750631277
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c430cc3c333f0cc3c3c3f0f0000c330303c0c0f00c
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccbf3cdf00c833320cf3733cdf033430cdcc334f3cd
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cfbc33e03cf8cf3ef00f8033efccc803f2300f8c33e
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3cc0cc30f3cfcf8ff3effcfb30f3
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 750655277
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff2c0f83f233f7cfdc0cb3f2
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 750671277
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3e30cfff2cfc8ff2c0fbcfdc3c4cfdf330030f0c0ccc03c43f2
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 5934567277
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0cccf3300f1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0ccc33303ccfec0f80fec3fbcfe
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 11054567277
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3c43f2cfcbc3100c0cccf3300f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cccfec0f8c3ef0fbcfe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 12334567277
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcb03e0fcb3f23fcbc3103c7ccc00c0ccc30c70f1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc33003f00f00cf033c3f8cfef3f8c33
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 16174567277
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c33c0f8ff2ffc8cfe0fc80f1c3c7ccc00c0cccf0c73f2
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 18734567277
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cccfeffcb03ef3fb3f2c3c43f2f0c40303333ccc03c4ff2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 21294567277
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c33c0f8ff2ffc8cfe0fc80f1c3c7ccc00c0cccf0c73f2
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 23854567277
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c33c0f8ff2ffc8cfe0fc80f1c3c7ccc00c0cccf0c73f2
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 878575277
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffcb03ef0c83f23337ccd00cb3f2
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 878583277
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33cfc8ff2ffc80f2c3cb0323337ccdf0c83f2
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 878591277
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33ffcb03ecfcbc320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 878615277
noncomputable def c909tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b568076d249aa601d9ea00038003814000efb0e050f068076d24000187d86026a9800050c00000000601a9380001809a8e0000601ba9800050c
noncomputable def c909tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf67e1f026a9e1f653c6ea787d94f26a9d9f853c6ea601d94f26a9d9f653c9aa767d9ea1ba9d9f67a89aa601d94f1ba9d9f653c
noncomputable def c909tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900926166952) c909tlll c909tllr
noncomputable def c909tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfc3ec76ad48003b1d54d4000ec775350003b1d0000000ca040003ec32816d5b67e3550f06d9f67e86d5b67d9fa20d48003b1d
noncomputable def c909tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab74fb3ed355353ecfb4dd4d4fb3ed360dd3ecfb4dd4d43b3ed360dd0ecfb4d836afb3f0d6adabecfc3554d43b3ed36add0ecfb4d
noncomputable def c909tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32278117429) c909tlrl c909tlrr
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032631323988) c909tll c909tlr
noncomputable def c909trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20da80766beab6a01d9afaada800068e01e167d9a3807861f668e00000194e080005865382ab520000e095350000382d4d40000e08078000068e
noncomputable def c909trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54d43b3e76b53500039da8374000e76aadd00039da836b67e1afaadad9f86beab6b67d9afa0dae1f66beab6b87d9af953500039da
noncomputable def c909trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257770735294) c909trll c909trlr
noncomputable def c909trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab74fb3e78aadd0ecf9e254d4fb3e78a0dd3ecf9e2d4d4fc3e7695350ecf9e254d4fb3e76b5353ecf9da54d4fc3e76a0dd0ecf9e2
noncomputable def c909trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5afb3eb8cf06bf0fadb6d5afc3eb6db568ecfae36d5a3b3eb6cf06becfadb6d5a000120db568003adb3c1a3b3eb6db56becfadb
noncomputable def c909trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536982659) c909trrl c909trrr
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3656374876634) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2256065790850) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2cfc61f6b3ec01d9f87becf1d9efb0c0018000), (unpackWindows 15 3 5 0x156ea0dd55b5836add4e6a980f06d5a78375352a6aab5306a40038000), c909t⟩
theorem c909tlll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlll.values = true := by
  decide +kernel
theorem c909tllr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tllr.values = true := by
  decide +kernel
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900926166952) c909tlll c909tllr (by decide +kernel) c909tlll_closed c909tllr_closed
theorem c909tlrl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlrl.values = true := by
  decide +kernel
theorem c909tlrr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlrr.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32278117429) c909tlrl c909tlrr (by decide +kernel) c909tlrl_closed c909tlrr_closed
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032631323988) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trll.values = true := by
  decide +kernel
theorem c909trlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trlr.values = true := by
  decide +kernel
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257770735294) c909trll c909trlr (by decide +kernel) c909trll_closed c909trlr_closed
theorem c909trrl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trrl.values = true := by
  decide +kernel
theorem c909trrr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trrr.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536982659) c909trrl c909trrr (by decide +kernel) c909trrl_closed c909trrr_closed
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3656374876634) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2256065790850) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 878631277
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8ccdf337c32f3300f100c3c3033330f1
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc330cfb33effcb03ef0f8f3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 878655277
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffcb03ef0c83f233f7cfdc0cb3f2
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
