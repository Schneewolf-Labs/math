import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2093M : Machine 4 := unpackMachine4 8981231597
noncomputable def c2093tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf3fc3c0ccf0f33cfc0f03c3c000c0303c3c0f0fc3c
noncomputable def c2093tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1fccc7ff31003c7fc313fcf3ff3cfc0c40331
noncomputable def c2093tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c2093tlll c2093tllr
noncomputable def c2093tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33dff0f4033d0ccf7f03dfcfc7fff13c0f4fc3d
noncomputable def c2093tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0f3f7fcfdfcff430fd0fcf4ff3dffcf7f0fd
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c2093tlrl c2093tlrr
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2093tll c2093tlr
noncomputable def c2093trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf2fc3c80cf20f3c830f2ff0cbf332ffcc8f0f2
noncomputable def c2093trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0e3c03bf00e3f038fff200fc8f3f2fcfcbfff2
noncomputable def c2093trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c2093trll c2093trlr
noncomputable def c2093trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce3f33bfcce3cf38f0cefcc38ff0effc3bf0ce
noncomputable def c2093trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0333c3ccf3f33cf0cffff3800cf0c33ff0cf
noncomputable def c2093trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2093trrl c2093trrr
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2093t⟩
theorem c2093tlll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlll.values = true := by
  decide +kernel
theorem c2093tllr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tllr.values = true := by
  decide +kernel
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c2093tlll c2093tllr (by decide +kernel) c2093tlll_closed c2093tllr_closed
theorem c2093tlrl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlrl.values = true := by
  decide +kernel
theorem c2093tlrr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlrr.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c2093tlrl c2093tlrr (by decide +kernel) c2093tlrl_closed c2093tlrr_closed
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trll.values = true := by
  decide +kernel
theorem c2093trlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trlr.values = true := by
  decide +kernel
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c2093trll c2093trlr (by decide +kernel) c2093trll_closed c2093trlr_closed
theorem c2093trrl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trrl.values = true := by
  decide +kernel
theorem c2093trrr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trrr.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2093trrl c2093trrr (by decide +kernel) c2093trrl_closed c2093trrr_closed
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 10261231597
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf13fc4f3c00c033030f00f1
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ceff3bf0e0cc83f2f03bcce
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 14101231597
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fcbc0e03c403030f0cfd
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 15381231597
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33d0c3f4333d0c0f7f03d3ccf7f33cfc0c4333c000c0303c3ccf000f1
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fffcff003fc0cff0f3fcf00e3c33bf0f2fc0c8f0f200fcbf0ce
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 20501231597
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380fffc383f2f03bcce33f40f10fc4c3c00c03f03cf0ffd
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 21781231597
noncomputable def c2098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce03fff0e0fcbc0ef3383f133f4f3c00c0c3c03c4ffd
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2098t⟩
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  decide +kernel
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 23061231597
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fcbc0e03c403030f0cfd
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 1694831217
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf13fc70f000c3030ccc33f0
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fff38303303fcce0fcbc0efc383ce
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 2334831217
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f103c30f000c3030ccc33f0
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce0cccc0ffc3bcce3ff43f2f0383ce
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 2526831217
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cf13fc4cfdc3c33f000c3030ccc00f1
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c0f30fccc0f0f3bfcef03bf0ef338333
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 2590831217
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cfdf3f7c3203c70f100c3031f0c7c3d
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f333bcce3fcbff2f038c0f
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 5214831217
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e3fcbff2c00fcfd0fcb0f100c00f133f73f2
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 5534831217
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff038003c00ccfd0fc80f100c0c3003f4c0e
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 5854831217
noncomputable def c2106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c2106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c033ffc8c0ef03b033
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2106t⟩
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tl.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106tr.values = true := by
  decide +kernel
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 6174831217
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f038cfd0ff4ffd3fc00f100c0cf00fc03f1
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c3f3cfccc0fc0cc0f3f338fceff3b0f3
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 7710831237
noncomputable def c2108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c40300030cfd
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  decide +kernel
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 7710831257
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331c0c7c310cc7c0c00c000c3030031
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f4c3d03c7cf1ffc7c3d
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ef3c83f2ffc80f2fff7c32fcc8cf2
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ffce333bcce3f38c0f
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 7710831337
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c40300030cfd
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 7710831357
noncomputable def c2111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c7c0c00c000c3030031
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3d00f4c3df0f7f3d
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2111tll c2111tlr
noncomputable def c2111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0fcbff2f0380f2f0c8f32fccbcf2
noncomputable def c2111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff338fceff3bc0f
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2111t⟩
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tll.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tlr.values = true := by
  decide +kernel
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111trl.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111trr.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 7710831437
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c3f2303bc0e03c40fd00c0c3000f0cfd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 7710831477
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbff133f4ffdfcc40f100c003cf0c7cf1
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce303c30f333bcce0fcbc0efc38fce
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 7710831537
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0ff33bc0efc3bfce3ff43f133f403c00c00f003c43f2
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 7710831557
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fcbc0e03c403000f0cfd
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 7710831577
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f331ffcc7f031000c0003c030f3fc31
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c830fd0f3f4303dff3c7f3f1fffc43c3d
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2116tll c2116tlr
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c3c0f0cc3cffce3f338f3ce0c03cff0e3f038f30e00fc8f3323fcc800f23c038f0ce
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 8990831217
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7cf1ffc7f3100c0031f0c40f1
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff4cfdf0f4f3dfcf7cfd
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f03bcf23ccbf3203c83f2
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff338fceff3bc0f
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 10654831217
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0e000c3f200c00f133f400e
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 11294831217
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0ff33bc0efc3bfce0fc8cfd3ff40f100c00f00fc400e
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 11934831217
noncomputable def c2120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c00f133f7c0e
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  decide +kernel
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 12574831217
noncomputable def c2121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0fff3bf0ef3380330fc8cfd3ff40f100c00f00fc7c0e
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2121t⟩
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  decide +kernel
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 14110831217
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0e03c4030f0c0cfd
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 15774831217
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd0fc8ff1ffc4cfd03c4cf100c3c31fcc7cf1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f0f38fcefc38ccef33bfce
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 16414831217
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd0fc4ff1ffc40f133c7c3100c00f0fcc7cf1
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfffce0cccc3ff3383cef03bf0e3338fce
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 16670831217
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233cbc3d00c3c3103c4cfd
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff038ccef33bc3f
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 18654831217
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0ef0ccc3f33f7cfd00c3c3003c43f2
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 20510831237
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f2f0380f100c000c0330cfd
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 20510831257
noncomputable def c2128tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x332c96915c8cdf25a4572337cc5115c800005a4572012c96915c80001144572012cc5115c800000000600000011191c0001144647332cc5115c8
noncomputable def c2128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x522b281966e0001a5659b80002810000000ca04000222b281ccb25a4657337c969195cccb3144657337cc51195c04b25a46572ed38000281
noncomputable def c2128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80737278300) c2128tlll c2128tllr
noncomputable def c2128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x95228cc5966548a3316f992228cc5966e88a3316f9ba228cc5002400233140092228cc5000e000da54003a22b695000f48ada565992228cc5
noncomputable def c2128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x259ba22b7e5be6e88adf94009222b7e5966488adf96f99222b7e5be6402d331659b80b4cc5966f48a3316f9bd228cc5966402d3316f9b80b4cc5
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270972181701) c2128tlrl c2128tlrr
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271557121685) c2128tll c2128tlr
noncomputable def c2128trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c8000ba204b31446e88000456538201da000103b3768005a1ebe6f48adf973768000382966548adf96f99522b7e5966f48adf940000065382
noncomputable def c2128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x127969142ecc9e5a450bb327c51142ecddf14450b8076969142ecdf25a46e88076c51142ecdf31446e8812c9691ba2ccb25a46e88127c51142e
noncomputable def c2128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3516711115682) c2128trll c2128trlr
noncomputable def c2128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x922288bf966488a22fc003d2288b7966e02d22def9b80b48b7ccb2001697800380088b7ccb20016f4b37c8005bd204b20016978003a2288b7
noncomputable def c2128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6402d239ef9bd2288bf002402d239e59900b48e7966548a22fef9952288bf966e88a22fef9ba2288bf002548a22fe59bd2288bf
noncomputable def c2128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270921849023) c2128trrl c2128trrr
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3536795014190) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2502080485) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x2d0b48c511a45688ae9142228001000140018000), (unpackWindows 11 3 5 0x19be732c8259be6f2cdef994b3200259bb40038000), c2128t⟩
theorem c2128tlll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlll.values = true := by
  decide +kernel
theorem c2128tllr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tllr.values = true := by
  decide +kernel
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80737278300) c2128tlll c2128tllr (by decide +kernel) c2128tlll_closed c2128tllr_closed
theorem c2128tlrl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlrl.values = true := by
  decide +kernel
theorem c2128tlrr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlrr.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270972181701) c2128tlrl c2128tlrr (by decide +kernel) c2128tlrl_closed c2128tlrr_closed
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271557121685) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trll.values = true := by
  decide +kernel
theorem c2128trlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trlr.values = true := by
  decide +kernel
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3516711115682) c2128trll c2128trlr (by decide +kernel) c2128trll_closed c2128trlr_closed
theorem c2128trrl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trrl.values = true := by
  decide +kernel
theorem c2128trrr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trrr.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270921849023) c2128trrl c2128trrr (by decide +kernel) c2128trrl_closed c2128trrr_closed
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3536795014190) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2502080485) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 20510831297
noncomputable def c2129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfffcefc3bcce00fc3f233f4ffd03c403003c00cc0fc7c0e
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2129t⟩
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  decide +kernel
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 20510831337
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fcbc0efc380f100c03300330cfd
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 20510831357
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc40f13333ccc00c00f00333c31
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f433dffc4c3df0f4f3d
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fc8ff2ffc8cf2f0cbf3203cbcf2
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 20510831437
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f43f2f0380fc00c3c3030f00f1
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 20510831457
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c00f003f3cfc
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7c3d0fc7ff130f4f3d
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bff2f03bcf2fff7c32fcc83f2
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff338fceff3bc3f
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 20510831477
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfd3ff40f100c00f003f03f1
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30ffccef038f0efc3bfce
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 20510831497
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0e03c403003f0cfd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 20510831537
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff33bc0efc3bfce3ff43f133f40fc00c03f003c43f2
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 20510831557
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffccef03bf0eff38cfd3ff40f100c00fc0fc43f2
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 20510831577
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0e03c403003f0cfd
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 21790831217
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f303bc0e00fccfd00c00f103f43f2
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 23454831217
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc380ce0c0c3f200c00f133f7c0e
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 24094831217
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3ff33bf0e033bfce0fc8cfd3ff40f100c00f00fc7c0e
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 24734831217
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0fcceff38c3ff038ffd0fc80f100c033033f7f0e
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 25374831217
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3fff3bf0ef3383f30fc8cfd3ff40f100c03f00fc7c0e
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 37231217
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3ef3f43f203c4030f0c0cfd
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 2670831217
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230cbc3233f703df0f7cfd33c40f1c3c703100c3030f0c7cf1
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccffffb3fe3ffbc03f3fbc3e33f8ff20fcb3f2ffc83fe
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 3950831217
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cfdf3f43f2c3c4cf100c303003c7cf1
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f00cccfcff8ffec0fbc3e0ffbffe
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 5230831217
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cfdf3f43f2c3c4cf100c303003c7cf1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03c03cccf3ffbffef0f83fecff8003
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 9070831217
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf0c8f3df0f433dfcf4cf1f3c7c3100c303003c4c3d
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffffbc03f03fcfe0ffbc3ef3c83f233f8ffe
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 11630831217
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76800058e00000194e0800043793823b56376f3c40005a1bca1000f686db94ed5eddbcf1000e000da55abe3b6edd80000000ca040043ad0dc800000000601ab400001806af801bb760ed58003ca1
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b6a376dd9cedaeddb76701daedbad5ced5edd6e4301da01bad5ceda8003767000fb75a0dc0003ad091f000e375a0dced5800040301daede6ab8076bad05ee0001684900ced58dd6e43
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810099886) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d0deddb1bb7b7586eb3ad076dc01b80018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810099886) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 15470831217
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d33f7c3203c4cf100c3030f0c7cf1
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcffe33fbcfe0ffbffe
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 16750831217
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fcbcf133f40f100c303033c7c3e
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 18030831217
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc030fcbcf133f40f100c303033c7c3e
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 21870831217
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffd33c7cf100c303003c4cfd
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 23150831217
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fcbcf133f40f100c303033c7c3e
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 14254831217
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c30c0c40f1
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef00fc3e33cbcf20fc8cfe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 14318831217
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c3030c70f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fef00fc3ecfc8ff2ffc80fe
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 302831217
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fc3e3fcbff2000fcfd0fcb0f100c00f133f73f2
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 430831297
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0330fbcfd0fcbc3e03f7c0c03c7c3000c0c303030cfd
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 430831337
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333f43f2f0fbc0c00c000c30300f1
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 430831437
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fcfd0fcbc3ef0f00f100c3c3030f0cfd
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 430831497
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0f80f100c0c3cf0f0cfd
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 430831557
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0fc8c3e03c40fd00c0c3cf0f0cfd
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 14574831217
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc03f0fbc320fc8cfe33f4c3df0f7c3100c3c3003c7cfd
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 558831217
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330fbc3e33f403003c43f2
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 14702831217
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3ef00cc3f33f7cfd00c3c3003c43f2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 750831217
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f2f0f8cfd00c3c3003c7cfd
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 14894831217
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3f8cfdf3f7c3100c3c3003c43f2
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 14958831217
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfe0fcbc3ef3f8cfdf3f7c3100c3c3003c7c32
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 942831217
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0fbc3333f403003c43f2
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 1070831237
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc333fc83f2cfcbff233f40f1c3c4ccc00c300cf333cfd
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 1070831277
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c00ccc333ccc
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03ecfc8ff2ffcb03e
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 1070831337
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f403f23ff3000f10c3f4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f0f8f33e3fcfbf333
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 2) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 1070831437
noncomputable def c2173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cccfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  decide +kernel
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 1070831477
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f2f0f80f100c0cfcf3f0cfd
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 1134831217
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fcbc3e33f403003c7cfd
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 15278831217
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc3e33fbcfe33f7cfd00c3c3003c43f2
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 1333231297
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec03cff20fcb3f2ffcb0f133f7ccc00c0ccc03c7cfd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 14133231297
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3e00fcff2f3f43f2cfcbff2
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 1333231397
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff830ff0f8ffd0fcbcfe0fc4fcc03c43f000c00f03330cfd
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 2613231397
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fcbc3e03c40303330cfd
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 3893231397
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f3c0f800f200fc8f0fe0c3f400f10c0f433cc000c030ccfc0c4f032
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 2) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 7733231397
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc3efcf8cfd00c0ccc03c43f2
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 9013231397
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c7f031030c433cc000c030cc0f3303fcc
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f7fff10c0f7fcf1ffcc400f1fc3c7f3f1
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f800f200fc8f3320f3f4f0323f0c8ff32
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cfffe00c3cfcfe3ccf8ff3e3c3f8f3fe
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 10293231397
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cc40f10fc4fcc00c03f03330c31
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfefffbf3e00c83f2f0f80fe
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 15413231397
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3fefffbc3e3ff43f2f3f8ff133c43f13f300300fc0ccc03c4cfd
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 16693231397
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c4f3ccfcf33f0cc000c030cc3c33033cc
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf0320c3c8f0fd3c0f7f03d0c3f7f0fd
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2186tll c2186tlr
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfff0fefc0f8f0fefcfc803f20cfc8f3f23c0f8033f
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 20533231397
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff833ffcf83f2f0fbcfe33f40f10fc4ccc00c00f03f30ffd
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 21813231397
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc3efcf8cfd00c0ccc03c43f2
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 14133231497
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3ef3f00f100c3c3033f0cfd
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 3893231597
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ffbffe03f83f2f0fbcfe33f40f10fc4cfc00c03f03ff0ffd
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 7733231597
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f3ff3e0fcbc3ef3f80f133f4cfc00c03303ff0ffd
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 9013231597
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f4f0fd0fcf4ff3dffcf40f31003c4f0fc000c030fcfc3f00f3d
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3ff03e00f3c33cf3cfcbf3f2033c803f20cfc8f03e
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 10293231597
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc4ffc00c03f033f00f1
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fefffbc3e3ff43320fcbcfe
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 14133231597
noncomputable def c2194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  decide +kernel
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 15413231597
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 20533231597
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fffc3e3ff43f2f3f80f10fc4cfc00c03f03ff0cfd
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 21813231597
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83ff0fcbc3ef3f83f133f4ffc00c0cfc03c4ffd
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 23093231597
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ffc3f2f0fbcfe03c4cfd00c0cfc3ff0ffd
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1342831237
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2f0f8cfdf3f40f100c300cc3c43f2
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 1342831257
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233f403d30f7cfd03c4031f0c40cc00c300cc3330f1
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf33fbff2f0fb3f2c3c83f23fcbcfe
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 1342831337
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf0fc8c3ef0f80f103f400c00c0c30c030cfd
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 1342831437
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc0f00f100c0c3000f30f1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc3ecfc8ff2ffcbc3e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 1342831477
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcfdc3c4cfd30cb0fcf0c703c00c003c03f00f1
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fcfe033fc3effc8c3e33fb0cf
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 1342831537
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccff0f8cfe0ff4ffd0fcbcfe
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 1342831577
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbc3d33f7cfdc3f3c3100c303c03f00f1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff0f8cfe0fc8ff2ffcbcfe
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 2622831217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcbcfdc3f4cfd30c803dc0f40f100c3c31c3c40fd
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fcfe033fc3effc8c3e33fb0cf
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 5246831217
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff2f0fb00fcfcbcfd0fcb0f100c00f133f4ff2
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 5566831217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfd00fc80cf10f3c430fd33cc000f1000c0c03003cc030f1
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f33c3c30cfc0f0c0fc33fcf803fec000f0fc3
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 5886831217
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00fffc8c3ef0fb00f
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 6206831217
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e404efb64ff9013bed9c5a004efac40038003795000f548de54003813bec90000000ca04f2b0009de0fcac00277800790009dd80000000060000076a9180b41800277800005523281
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe9df7f2807fa77dfca00009df6a78077800058e01dfdaa563ad8b277dfc200000194e0adff813b7f5fffe04edfd716f813b7f5ffe404efb6407f813b7f53ffe04edfd40002465382
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3159218175705) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cadbed709c0790000b2fb418000309e56c00004830001bed520ff2b0000c273cac000120edf780095eeffde00257bbfffa77dfca3ffe9df7f2adffa77dfca3fde00257ba0cc0000483
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3168000966fb62c04ee1dc003d52b93fb7fe04ae4fffff812b93f95b09df6d5c07f812b93fc5be04ae4fc07976a9b2fb7e40026cbfff90009b2f000e002e4fcfff812b93f
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1097632619311) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3397226323914) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4efa04ef7daf6a90013548c0018000), (unpackWindows 17 3 5 0x7fffb7fe7fff16f80ff95b16c5bf2b1e56ffe56fc8ff900f2c5a168300038000), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3159218175705) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1097632619311) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 2) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3397226323914) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 7742831237
noncomputable def c2211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3f83f2f0fbffe33f40f10fc43f000c00f00c30ffd
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  decide +kernel
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 7742831257
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fcbc3e03c40300c30cfd
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 7742831277
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c33cf3c0f800f200fc8f0fe0c3f400f10c0f40f0c000c0030cfc0c4f032
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 7742831337
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf8cfd00c030c03c43f2
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 7742831357
noncomputable def c2215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf100c7c31fcc4f0c00c03300c33f0c
noncomputable def c2215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f7c3dffc403d30f4f3d
noncomputable def c2215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2215tll c2215tlr
noncomputable def c2215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c83f2ffcbf3230cbc323cc80f2
noncomputable def c2215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c2215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2215trl c2215trr
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2215t⟩
theorem c2215tll_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tll.values = true := by
  decide +kernel
theorem c2215tlr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tlr.values = true := by
  decide +kernel
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2215tll c2215tlr (by decide +kernel) c2215tll_closed c2215tlr_closed
theorem c2215trl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trl.values = true := by
  decide +kernel
theorem c2215trr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215trr.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2215trl c2215trr (by decide +kernel) c2215trl_closed c2215trr_closed
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 7742831437
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfd0ff4ff000c033033c033c
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff8ccf0f3fcfef0fbf3e33f8ffe
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 7742831477
noncomputable def c2217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4f3c00c03300cf3f3c
noncomputable def c2217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfdffc7c3dfcf7cfd
noncomputable def c2217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2217tll c2217tlr
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3ffbffef33ccfef0fbf3e3fc8cf2f3c83f2ffcbcfe
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2217t⟩
theorem c2217tll_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tll.values = true := by
  decide +kernel
theorem c2217tlr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tlr.values = true := by
  decide +kernel
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2217tll c2217tlr (by decide +kernel) c2217tll_closed c2217tlr_closed
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 7742831537
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3fbc3efcfbffe3ff43f133f433c00c00f003c43f2
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 7742831557
noncomputable def c2219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc3efcf8cfd00c033c03c43f2
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2219t⟩
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  decide +kernel
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 9022831217
noncomputable def c2220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf1ffc7f3100c3c310cc40f1
noncomputable def c2220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfd0cf4f3dfcf7cfd
noncomputable def c2220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2220tll c2220tlr
noncomputable def c2220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0f83f203c8cf2f3c8ff2
noncomputable def c2220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c2220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2220trl c2220trr
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2220t⟩
theorem c2220tll_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tll.values = true := by
  decide +kernel
theorem c2220tlr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tlr.values = true := by
  decide +kernel
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2220tll c2220tlr (by decide +kernel) c2220tll_closed c2220tlr_closed
theorem c2220trl_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220trl.values = true := by
  decide +kernel
theorem c2220trr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220trr.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2220trl c2220trr (by decide +kernel) c2220trl_closed c2220trr_closed
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 10686831217
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33efcf80c333f43f200c033003c7c3e
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 11326831217
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccff3f833efcfbffe0fc8cfd3ff40f100c03f00fc7c3e
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 11646831217
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ff3e000c30f33f43f200c033003c7c3e
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 11966831217
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffcf80030c3c3f200c00f133f7c3e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 12286831217
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f8ffd33f43fd0fc8ff003c4f3000c0c3033c00fd
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333fffe00cfcfefcf8cfe3ff8333
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 12606831217
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccffffbf3ef3f80330fc8cfd3ff40f100c00f00fc7c3e
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 14142831237
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f10c3f733cc003c700f13c030c0cc000c3c030c003033cc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fff33ffc30ffcc3fc0fff3c0f833fe00fcb03f230fcb33fe
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 14142831257
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233f703df0f7cfd03c7031f0c4ccc00c3c0cf3330f1
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff33fbff2f0fb3f2f3c83f23fcbcfe
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 14142831337
noncomputable def c2229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0fbc0c00c000c30300f1
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2229t⟩
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  decide +kernel
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 14142831357
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf4cfdf0f433d3cf7c3103c4ccc00c3c0cf330c3d
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0f8cfe33cbcf20fcbcfe
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 14142831397
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fcbc3e30fc0f100c3c30f030cfd
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 14142831437
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f2f0f8cff03c4cfd00c3c30f0f3cfd
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 14142831457
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c7c3d33f7cfc00c3c3c33f3c31
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 14142831477
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f133f7cfc00c3c3c33f3c31
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 14142831537
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33ffc3e33f4ffd0fcbcfe
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 14142831557
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c4030f0f0cfd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 14142831597
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c4030f0f0cfd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 15422831217
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fc3f2f3f7c32f0f4030f0c40f133f7c3e
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 16702831217
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cff33f403003c43f2
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 18046831217
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcffbf0033c0f833fe3cffbf0f10c3f400f1000c3c0303c3c403f2
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc30ff3c3fcf3ff
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 2) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 2) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 2) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 18686831217
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 20542831237
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f43f2f0f83cc00c000c03300f1
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 20542831257
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd0ff4ffd03c43f100c03f00f300fd
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffef0f8cfef3fbffe
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 20542831297
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f80ff3ff43f133f43cc00c03f003c43f2
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 20542831337
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfef0fbf3efff8cfd3ff43cc00c033003c43f2
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 20542831357
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4331fcc40f13f33fcc00c03f00f33c31
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f433dffc4c3df0f4f3d
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc8ff2ffc8cf2f0cbf3203cbcf2
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 20542831437
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 20542831457
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 20542831477
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefff83f233f4ffd03c40300fc03fc0fc7c3e
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 20542831497
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fcbc3e03c40300ff0cfd
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 20542831537
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcfe0fcbc3efff83f133f43fc00c03f003c4ffd
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 20542831557
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff0fbcfefff8cfd3ff40f100c03fc0fc43f2
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 20542831577
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffc3ef3fbffe33f4ffd00c03fc03c43f2
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 21822831217
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfef3fbffe0fc83fd3ff43f100c00f133f7c3e
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 23486831217
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83c3f0f8ffd0fc80f100c033033f7f3e
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 24126831217
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f30fc8cfd3ff40f100c03f00fc7c3e
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 24766831217
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fcfefff8cfff0f8ffd0fc80f100c033033f7f3e
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 25406831217
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cff0fc8cfd3ff40f100c03f00fc7c3e
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
