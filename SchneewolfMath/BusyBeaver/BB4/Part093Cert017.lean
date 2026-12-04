import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1742M : Machine 4 := unpackMachine4 10985440677
noncomputable def c1742tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdf1bc01feeacc00009000eeaccdf1bc000eeacce56f00000058c0000000000180e56e400000180000040000058c000099e278a9c
noncomputable def c1742tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x32010037c74f13afcdf2b700000201e56fcfffeeaccdf1bc3ffeeacce56fc3ffeeaccdf1bcfffeeacc0037c00007afc
noncomputable def c1742tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4036290039179980) c1742tlll c1742tllr
noncomputable def c1742tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8b0000038206f8dffdd3e61df2b7ffdd3e6106f8d3fdd3e610001b000ffe390001b9e27fe3906f8d01dd3e61df2b73fdd3e61
noncomputable def c1742tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xe3795000fffba0013500007fbae379500007fba0000001feeda6000009e27838200000000ee99206f9500000b9e00000c4feeda6
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3058888593113986) c1742tlrl c1742tlrr
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3926042490189841) c1742tll c1742tlr
noncomputable def c1742trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6f95fba78bceadf95ffffffbadf2b7000ee9c2adf953fffffbae379501ffffbaadf9501ffffbae37953fffffbae3795ffffffba
noncomputable def c1742trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1bfba789f206f8dfffee9f2df2b7fffee9f206f8d3ffee9f20037cfba786d60013574f13fe206f8d01fee9f2df2b73ffee9f2
noncomputable def c1742trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3832111662806) c1742trll c1742trlr
noncomputable def c1742trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x99e27f75700009000ff757df1bc000ff7570037c3fdd3c370000001dd3483000040000772fe56f00000772f0037cffdd3c37
noncomputable def c1742trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x74f13c6f06f9501dd3c5f06f95ffdd3c5fdf1bcfffff757e56fc01fff757df1bc3ffff757e56fc3ffff757e56fcfffff757
noncomputable def c1742trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3924964486936407) c1742trrl c1742trrr
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3304092803) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3060580811276218) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 5 0xfffff3ffff01fff9e27f000ff9e278fba7874f13ffdd33fdd301dd3fffee3ffee01fee000ee0000700000), (unpackWindows 11 4 5 0x37ce56fcdf1bc0001bdf2b706f95e56f006f8d000090000400000), c1742t⟩
theorem c1742tlll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlll.values = true := by
  decide +kernel
theorem c1742tllr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tllr.values = true := by
  decide +kernel
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4036290039179980) c1742tlll c1742tllr (by decide +kernel) c1742tlll_closed c1742tllr_closed
theorem c1742tlrl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlrl.values = true := by
  decide +kernel
theorem c1742tlrr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlrr.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3058888593113986) c1742tlrl c1742tlrr (by decide +kernel) c1742tlrl_closed c1742tlrr_closed
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3926042490189841) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trll.values = true := by
  decide +kernel
theorem c1742trlr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trlr.values = true := by
  decide +kernel
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3832111662806) c1742trll c1742trlr (by decide +kernel) c1742trll_closed c1742trlr_closed
theorem c1742trrl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trrl.values = true := by
  decide +kernel
theorem c1742trrr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trrr.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3924964486936407) c1742trrl c1742trrr (by decide +kernel) c1742trrl_closed c1742trrr_closed
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3304092803) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3060580811276218) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 10998240677
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c80c10f07c3203f033c3cf003c00c00f030f03fc
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cffe03ccccf3cf8c3e0cf8ff233cbcf2ffc8cfe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 11001440677
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83320cf0f3c00c003c30f00c1
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc833e33cbcf23fc80f3
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 11011056677
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200cc8f30d0cc37330dfcc3700c130307003c000c0003c00307c0c1
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf330ccbc332c33cc3cf3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 11011072677
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc343032cc307300d0cc37300100304003c000c0c030300f030c1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333cccf30033cc0cf300ccc0f300cc83332cccc80cf3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 11011096677
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003433c00c033000f0001
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033ccf230c83323cc8ff2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 11081440677
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3320cc3b03320c0c8033230ccb00c130307003c000c0003c00307c0c1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf33cc3bf30ec33cc3cf3
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 11113440677
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266001f0c40999d8fc514cf1bdb22f017c6f6c8bc0000000c80417c00ec8bc4cf07db22f133c000089c00000000600002000058c4cf003b22f017c1f6c8bc
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f888007db29e2203ef6c8004b1f499e0000c7d2e9a7888007db29e220000e0800031f43820267b63f14400bed8fc5101160000e0800000ec792
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3118005329) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbef6c7e20000fa1d20c0999f6c7e2002e7db1f88099ef6c7e2be23bdef6c800480ec9be9e227def6caf889f7bdb29e23bdef6c809980ec7e2
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ed8fa4f0001b63e97d33c6f7b64705f1bded91c0049d8fa4f05f003ed91d33c1f7b6470008001d8bd33c00076474cf003ed91c17c1f7b647
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30995587) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266457877938) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb63e9b63cec7ef6c3ed803b00038000), (unpackWindows 7 3 5 0xbe133c0017026600240020000), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3118005329) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30995587) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266457877938) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 11145440677
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc001c00f000fcc03f300f0000c30030003c0003c
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0403c1c0f0700c1c0c04c30100304c0c1
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03b0c0e33038300e00ccb033230cc80c0e
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cf30f0033c330fc33ccccf30f3cf330f
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 11161440677
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c130c833c00c033000f0001
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f033c0f333c8ff20038c0f
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 11177440677
noncomputable def c1752tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40b5e00078ce5531d40d8000073954c7503600078ce553102d740000000b0c0000000000000c0102d7100000003000000040000002c30001d8000001df38
noncomputable def c1752tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x31004001d40e4da4cb7c7502d70000001004001d80e4da4df6840b5e01e38ce5531d40d8238e33954c40b5e08e38ce5530001d4000001cb7c
noncomputable def c1752tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107922152571508044) c1752tlll c1752tllr
noncomputable def c1752tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d0001df420407503638ce4e0697502d78e339381a407503478ce4e06900001d0001ce818400007536936a06101d40d00739381a5d40b5c78ce4e069
noncomputable def c1752tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7501ce4da34b800000001ce61d26000000693698749800000000073931200010b0000001c08b5d02c0000007020000004da4da1c0807502c00000171e
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8054828945537) c1752tlrl c1752tlrr
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107884461847793681) c1752tll c1752tlr
noncomputable def c1752trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40d8158e38e38ce903605478e38e33a2d78151e38e38ce903605401e38e33a40d8150000078ce903605400078e33a2d78150001e38ce8b5e05401e38e33a
noncomputable def c1752trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7502d78e38ce4e09d40b5c78e33938201d40d8e38ce4e0807503401e3393827502d70001ce4d0800007633936934201d40b8ce4da5d3807503478e339382
noncomputable def c1752trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 819098107374003002) c1752trll c1752trlr
noncomputable def c1752trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7503600001e3395c001d4238ce4da370000090001ce613d02d74000001ce2f000000007393240c00002536936981f00000400000738bc001d4078ce4da37
noncomputable def c1752trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x39369369dc07502c01ce4da5f01d40b8e3393697dd40d8238e38ce5740b5e00078e3395dd40d8078e38ce5740b5e01e38e3395d02d78238e38ce57
noncomputable def c1752trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107922120628031063) c1752trrl c1752trrr
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 112971598083) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 514722725530926) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x8e38e31e38e30078e30001e34da4da8ce4da3936938e33931e33930073938e38ce1e38ce0078ce0001ce000007000000), (unpackWindows 10 4 6 0x40b5e075036000001d7502d700075040b5d001d40d01d40b000004000000), c1752t⟩
theorem c1752tlll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlll.values = true := by
  decide +kernel
theorem c1752tllr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tllr.values = true := by
  decide +kernel
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107922152571508044) c1752tlll c1752tllr (by decide +kernel) c1752tlll_closed c1752tllr_closed
theorem c1752tlrl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlrl.values = true := by
  decide +kernel
theorem c1752tlrr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlrr.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8054828945537) c1752tlrl c1752tlrr (by decide +kernel) c1752tlrl_closed c1752tlrr_closed
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107884461847793681) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trll.values = true := by
  decide +kernel
theorem c1752trlr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trlr.values = true := by
  decide +kernel
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 819098107374003002) c1752trll c1752trlr (by decide +kernel) c1752trll_closed c1752trlr_closed
theorem c1752trrl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trrl.values = true := by
  decide +kernel
theorem c1752trrr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trrr.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107922120628031063) c1752trrl c1752trrr (by decide +kernel) c1752trrl_closed c1752trrr_closed
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 112971598083) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 514722725530926) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 11193440677
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3c0cf03ccff200f8c0f3cc8c320cc833c00c003c0304cf2
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 11270240677
noncomputable def c1754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fc333f0c33c000f0c03c33cf003f030fc0c0f0000c0c030333c0cff0
noncomputable def c1754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c83fc1ccf040fc1cff0430c1cc304cffc30ff00ffc0030433c1
noncomputable def c1754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1754tll c1754tlr
noncomputable def c1754trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cecc33b330ecffcb300ecfc3b30f2cf3c83f320cccb3332cfccb33f2
noncomputable def c1754trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf3033c0ccf3333f3fce033cf33cecf33833ce0ff3800cf
noncomputable def c1754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1754trl c1754trr
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1754t⟩
theorem c1754tll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tll.values = true := by
  decide +kernel
theorem c1754tlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlr.values = true := by
  decide +kernel
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1754tll c1754tlr (by decide +kernel) c1754tll_closed c1754tlr_closed
theorem c1754trl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trl.values = true := by
  decide +kernel
theorem c1754trr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trr.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1754trl c1754trr (by decide +kernel) c1754trl_closed c1754trr_closed
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 11279840677
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c32003040fc10c0c80c3c000c003f0000f003fc
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3303cc30f0033c0cf30ccc830ce0f338c00f
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 11308640677
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc83c10ff00c10cf00300fc003c03f0c32
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33cffe33fbcfe3cf8c3ef0f833efcfbffe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 11334240677
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1cc30403c1003040cfc333f030c1003f0003c300f0c0f0000c0c030333c0c0fc
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f330e033ccc0cfcc03b33320c03803320c0cb30320ccc8330e
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 11343840677
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032ccf04303200f0430c1cc30433c1333f0c0fc033f0c03c000c0003c003f000c1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c0cf3333ccc0cf300cc330eccc38300e0cccb3332cc038c0f3
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 11369440677
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3201000003ba29201011baef7ae9c4011ba3f7ae9c4266ba3f7ae9c4266baef7ae9c4011ba01fae9c400004746d1ca4011ba000ee9c4266ba0000099c0000000000180000040000058c0000401dd1ca4266ba01fae9c4
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xcd753000fdeba2375301fbdeba2375300007eba00000000ee89200000eba3689223753000fdeba0008b000003820008def5d1d5901335ef5d1d590008d3f5d1d590133500007d390008d01dd1d59013353f5d1d59cd75300000382
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2376241665) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x8def7ae8ea01335ef7ae8ea0008d3f7ae8ea01335000ee8ea0008d01fae8ea013353f7ae8ea000043ba366e600099000eeac600099eba36ac623753ef7bdeba237533f7bdebacd7533f7bdebacd753ef7bdeba00004eba366e6
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x9901dd1b5700099ef5d1b57011baef7bd74f011ba3f7bd74f266ba3f7bd74f266baef7bd74f011ba01fbd74f266ba0000774f011ba000fd74f000043f5d1b3700000746d1483000040000772f00004ef5d1b37266ba01fbd74f
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31265923) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3614451236069050) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xef7bd3f7bd01fbd000fdeba36746d1ef5d13f5d101dd1ef7ae3f7ae01fae000ee0000700000), (unpackWindows 7 4 5 0x266ba011ba00099013350008d0000400000), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2376241665) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31265923) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3614451236069050) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 11372640677
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf320cc8f3233c8c3203043c103f003000f033c0ff3c32
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 11593440677
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0cf03033cc0ecf04fc130c8303
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 11625440677
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f00f000c3030c3c00fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcc0cf03fc0cc3230f8fc10f073c1ff04303
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 11651040677
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c0cf030403000f0c32
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 11907040677
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83030304c3200c003c0cf0f32
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 11971040677
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf20c0c001030403c00c03300cf0c32
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 12227056677
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033c0cd0f34c3200040c100c0cf000f000d
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 12227088677
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf33c8c323cc8ff2030403c0cf0cf000c03303fc03cd
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 12227104677
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320334f3c03043cd30f0ff000f0f3000c0c3033c033c
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c0f30c3cccf00ccff2ffc8cf23ccbf32f3c8333
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 12227136677
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf307c3d03070c1330403cc0f0cf000c3030f3c3c01
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccccf33fccfffd30cb3fdf3f43fd3ff4333
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 12291040677
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3ccc333cccff33f3070c1330703c00c003c0304c32
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 12550240677
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1333f0c0fc033f000c1300f0ccf0000f0c0f0000c0c030033c000fc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3033c3333ccc380333ccccc300ecc03830320cf0733c1cc0c8330e
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 12585440677
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2266001e8a53198007a290000000c8053189d4d8cc8c62753633000029a32010112753633133a000079c8ce80001e70002000048c000000006000001d4d180000875352308989d4d8cc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x131980ea6d38c6603a9b4e33a000753f0008001d49d33a000753f226603a9b4d31880ea9b68c6203aa6d804480ea9b601120000e0a7478000382226203aa6d800000ea693
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412026821161) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x119d133a46334c6644ce318a631226202240020000), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412026821161) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 12588640677
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320ff00c10f0433c00c00f000f00fc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf23ccbf3233c8ff2
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccc00f303fffe33fbcfe3ff8033
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3c3ff0f033fccf
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 12591840677
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff033c00c00f000f00fc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3fc8c3ef0f8f3203043c130c8cf2
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fccfffe33fbcfe3ff8033
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3cf0f003cc0ff03ff0f
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 12611040677
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83330304c3200c003c0cf0f32
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 15939064677
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff0cfcc32330f33f30370c1330703c00c003c0307032
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 15875072677
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cb003030403000f0c0d
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16387072677
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c32c0cc0c100c0cf000f0c0d
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16515072677
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330703c00c303000f0c01
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f30c8cf2c0cc0ff
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 16579072677
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330703c00c303000f0c01
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f30cb03333cc0ff
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 16678312677
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8c3e30cbc3233c80c1333403c00c3c30f0f3ccd
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f33fbcfe0cfc0ff
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 16678384677
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ffbffef0f8c3230f83fe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 16678392677
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3000f00c1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 18371088677
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc0d00c003c0304c32
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 18371192677
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c003c0304c32
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 18454240677
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200c003c0304c0e
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 18486240677
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0c100c003c03f0c32
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 18627088677
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c13337ccd0cf0f3c00c3c3000f3f3c
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3cbc3330fccff
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 18627096677
noncomputable def c1789tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76b1a5c46dea3c69710007471a5c46deb1c69711b7a800058c00000000601b748000180000800016300070f1a5c4
noncomputable def c1789tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8db8003c256debac6a3a0000000320100018d69c45b7ac71a8e8001c3c6a3a1b7a8f1a8e8001d1c6a3a00076b1a8e8
noncomputable def c1789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888421520836) c1789tlll c1789tllr
noncomputable def c1789tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76b1ad35001d1c6b4d5b7ac71ad350009ac6b4d5b7a8f1ad35ab6e000f0940020f1ad35001c3c6b4d4002471ad35
noncomputable def c1789tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x468078d5d236f8d6b155cdbe35ac55ab6f8d6b155cdbe351c5500018d45ce4000635a739236f8d47156adbe351c55
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888421522741) c1789tlrl c1789tlrr
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983066946597) c1789tll c1789tlr
noncomputable def c1789trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f558000382039bad63576f56eb58d5d01160000e0af56ea38d5dbd5a01e3574046ea38d5d039ba8e3574046eb58d5d
noncomputable def c1789trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f568000b9f236e000120eadb8000483011a0002e7c0e5eb589eabd5601e27a80e5ea389eabd57a8e27aaf55eb589ea
noncomputable def c1789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61606431210) c1789trll c1789trlr
noncomputable def c1789trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f568078bcf001dac4dabdb7aeb136af039a01e2f3c00747136af6dea001dabc0070f136af6dea3c4dabdb7ac7136af
noncomputable def c1789trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adbe35aae3736f8d46b8eadbe351ae3736f8d6ab8dcdb8003ae3bd5ba8e2f3c0e6eb58bcfbd5bad62f3eadb8003ae3
noncomputable def c1789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61985754063) c1789trrl c1789trrr
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901295) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874867549) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x31ad6b1a8e343c6b5ac6a3800f18d440018000), (unpackWindows 10 3 5 0x2adbb9b7236edbd40075ead039a02340020000), c1789t⟩
theorem c1789tlll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlll.values = true := by
  decide +kernel
theorem c1789tllr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tllr.values = true := by
  decide +kernel
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888421520836) c1789tlll c1789tllr (by decide +kernel) c1789tlll_closed c1789tllr_closed
theorem c1789tlrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrl.values = true := by
  decide +kernel
theorem c1789tlrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrr.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888421522741) c1789tlrl c1789tlrr (by decide +kernel) c1789tlrl_closed c1789tlrr_closed
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983066946597) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trll.values = true := by
  decide +kernel
theorem c1789trlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trlr.values = true := by
  decide +kernel
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61606431210) c1789trll c1789trlr (by decide +kernel) c1789trll_closed c1789trlr_closed
theorem c1789trrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrl.values = true := by
  decide +kernel
theorem c1789trrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrr.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61985754063) c1789trrl c1789trrr (by decide +kernel) c1789trrl_closed c1789trrr_closed
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901295) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874867549) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 18627112677
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfccd30cbc32f0f00c100c3c3000f0ccd
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33fc33ff3ccc3ff0fcf3f
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 18627192677
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f3f4c320304030f0c003c33f4c3f
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 18972640677
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc0cf00fc00c03f000f0cfc
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e3cc8cf20f0403230c8ff2
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf33f3bfcefc38ccef33bc33
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 19004640677
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3203f0cfc00c03f000f03fc
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cc3f330fc3fef0f80fe33f8ffe
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 19011088677
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf334c323cf3f3c00c003c0cf00c1
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 19011096677
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003433c00c033000f0001
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1795tll c1795tlr
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccccf23fcbc33f3ccf3f
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 19011112677
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333fcbc333ccbfcd30c8cf20f34ccdf33433c00c003c0304fcd
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 19011192677
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cfcfd30c80c100c003c33f4c3f
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 19094240677
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c3233cbcf23cf3f3c00c003c0cf00c1
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 19126240677
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33fbc3330fc0c100c003c0ff0c32
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 20489504677
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc00d0c0c830ce00ff000c1000c003f0000f00fc1
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 20489584677
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff400c103f04c03d000f003fc000c003f003fc00ffc
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3fce003fc03ff0ffc830ce0c0c830f20cfc833ce
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 20556640677
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc1c0ff0c3fc00304003cc00f303f0000c003f030fc003fc
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc30cecc338c0c3c00c8303233f043fc1cff04c00e
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 21004640677
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x226c03c9d180449e51b2e01135946cb889b000071e01120000e0936700003820112001ecb80001d6d201000928ad2d00000003201000128ada4000000001800008000123000000eb690000803ad2d0000456d201
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89b56b593b226c03d64ec89b1eb593b0009594569c00200075a70008794569c89b000793b01127aca36936756b5aca011203ca36936700f5aca226d5ac9d193670007aca4d9c7ad6b28044d6b28da
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591395497798) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6a7ad407ad6b23d6403cab289e51945603ac0038000), (unpackWindows 4 3 5 0x226c02240020000), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591395497798) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 21068640677
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x448007a2e4d1c0000e0889a000071e000105b48040000003201000075b480404480003820009082d2d00004e0b690000803ad2d000000eb69000000000600002000048c0001082da400024e0b4b4
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44ce738530112784e14c044c2738532268001e0ec00242705a7000939c169c04480f08530008001d69c89a42739c2226939ce70889a00f09c2011309c28b8044ce70a2e2268784e7080021e105a7
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18419354158) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9ce709ccf09ce7084e078400784e0b841603ac0038000), (unpackWindows 4 3 5 0x226802240020000), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18419354158) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 21196640677
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003230ff000c103f07303c000c003f0000f003fc
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fc00ff0c3ff30ce3c0c8c00e0c338c0f3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
