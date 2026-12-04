import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1745M : Machine 4 := unpackMachine4 18988641537
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8c3203043c1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fcffefffbcfe03f8cfe0ffbc33
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 18988641577
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c803ef0f80c100c0cfcf3f0c32
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc330ff8ffefff8c3f
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 18988641597
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0ccc3200fbcfc00c0cfc0304c3f
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20524641237
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c1ccf3000c103f07000c3033303f0000c003f030fc033cc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ff3c3fcc3fe00ffb03fe003fcf03e0c3fbf032cff043032000fb30fe
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 20524665257
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f30ff000c03f0cfc3ff0
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f34fc1c3043c1cf07fc1
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3f803eff34c32f0c8c3e
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 20524673257
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ff00f333cc0fc33f000c00f0c3c0ff0
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cdcf04fc103070c10f07fc1
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80fec3f8cfe00f8c3eff34c32f0cbc3e
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccfff3fc3ff00fc0ffcff8ffefffb0ff
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 20524689257
noncomputable def c1751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f303cccf30f0c0c3330cfc30ff00fc33f03cc00300cc3330fcc3ff0
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd33340cdc337ccd3f043c1cf04cc103070c1f307fc1
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1751tll c1751tlr
noncomputable def c1751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfb33e3cfbc3ec0f8c3e0cfbff2f3c8ff2fcc8c32f0c8f3233c803e
noncomputable def c1751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fffffb3fe3ffbcfec3f8cfe0ff80ff
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tll.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tlr.values = true := by
  decide +kernel
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trl.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trr.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 20524705257
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ead2010112f7d6590000000320100007ab480404480f59640000000060000000f5690000165d5a400449df5964
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89c9df68ae0008000123889c800089e227203da2b80448000382226403bed548991defb552264f7bed553988000382
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590826470229) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x139880077da0112001f3580449ecbcd60112fb2f3580449df65ca000803d52d800259754b6011203d9728044bdf65ca
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89cbdefac72272001eb1c89c80efac7227277beb1c0021ecbaa74e6277bdf69398bdef7da0008001ea9c0023ecbaa7
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1346607445978) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591830935726) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7bec77d807b597501eaf7bcef780ef7d967b2c0038000), (unpackWindows 4 3 5 0x227202240020000), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590826470229) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1346607445978) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 2) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591830935726) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 20524785257
noncomputable def c1753tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33190007bd52264001ef55f190007bd500007ab4804044dd759640000000c8040002ead2014e6375d64f139880f593c8be375d64f00005d756900000000060000000f56908be203d64f004480f5964
noncomputable def c1753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89c80f78ae7c5e03de2bb31780f78aecc5e0002278002000048e7c5e000227889c800089e8be20000e0b3192eebbd501120000e088992eebbd57c647baef573191eebbd57c64bbaef553988000382
noncomputable def c1753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590858861525) c1753tll c1753tlr
noncomputable def c1753trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x139880077de0112bbaf35a2f880077de0112001f35a2f8dd775ca4e6375dd7280449eebcd64e6203dd72804480f75ca8be203dd72800200f54b6cc5f75de2b889cdd778ae000975d52d8044dd775ca
noncomputable def c1753trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89caeebac77c5ebbaeb1f317aeebac7cc5e7baeb1c89c8007ac77c5e7baeb1c89c9eebac77c5e001eb1c0021eebaa70008bbaea9d398aeeb7de4e627badf7a2f8aeeb7de0008001ea9f3178007ac7
noncomputable def c1753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403200841694) c1753trl c1753trr
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136710019246) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee03deeba80f55dd67bac0038000), (unpackWindows 8 3 5 0x22729cc62f8e62f7c5e02240020000), c1753t⟩
theorem c1753tll_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tll.values = true := by
  decide +kernel
theorem c1753tlr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tlr.values = true := by
  decide +kernel
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590858861525) c1753tll c1753tlr (by decide +kernel) c1753tll_closed c1753tlr_closed
theorem c1753trl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753trl.values = true := by
  decide +kernel
theorem c1753trr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753trr.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403200841694) c1753trl c1753trr (by decide +kernel) c1753trl_closed c1753trr_closed
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136710019246) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 20524641277
noncomputable def c1754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccc0f30c3cc0cf30c3f0000c003f0c0fc003cc
noncomputable def c1754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cb3fc10c0c8cfc1c03040fc1c3f043fc1
noncomputable def c1754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1754tll c1754tlr
noncomputable def c1754trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fb00fe303f8f03e000f8303ecc0f800fe
noncomputable def c1754trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fc30ffcc3fc00ff00ffb03fe30ffb00ff
noncomputable def c1754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1754trl c1754trr
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1754t⟩
theorem c1754tll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tll.values = true := by
  decide +kernel
theorem c1754tlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlr.values = true := by
  decide +kernel
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1754tll c1754tlr (by decide +kernel) c1754tll_closed c1754tlr_closed
theorem c1754trl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trl.values = true := by
  decide +kernel
theorem c1754trr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trr.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1754trl c1754trr (by decide +kernel) c1754trl_closed c1754trr_closed
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 20524649297
noncomputable def c1755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34fc1ff043cdc3043c13f33fcc03073c1
noncomputable def c1755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1755tll c1755tlr
noncomputable def c1755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f80fec3f8cfe00f8c3eff34c32f0cbc3e
noncomputable def c1755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffccfff3fc3ff00fc0ffcff8ffefffb0ff
noncomputable def c1755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1755trl c1755trr
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tll_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tll.values = true := by
  decide +kernel
theorem c1755tlr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tlr.values = true := by
  decide +kernel
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1755tll c1755tlr (by decide +kernel) c1755tll_closed c1755tlr_closed
theorem c1755trl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trl.values = true := by
  decide +kernel
theorem c1755trr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trr.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1755trl c1755trr (by decide +kernel) c1755trl_closed c1755trr_closed
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 20524729297
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff033303f000c0cf0f3c0ff0
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43c13f33fcc03043fd
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1756tll c1756tlr
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfffcff0fff0ffc0fc0ff33fcffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 20524641337
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3030c3c33f0c0030c0c00c03300fc3c0c
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233c8c32ff300c10f07c32
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03fbc3effc803e30f833e
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0ff8ffefff8cff
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 20524649357
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcf0ff0c3f8003e3c0f803fe0c0c80fc103c3433cc000c003f000307f032
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 20524689357
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x227200022793988000382000800012380022ef2a250000fbb48040021ef2a2501120000e080004a8d201011375de5900000003201000127dda40000000018000017951a4000000f7690011203de5900001eed201
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89caeebbc72272001ef1c89c9eebbc70008001ee9c0448007cde0113793f3780025e4fba701127bc9f4939880f75ca4e6375dd72889c9ef28be000803dd2d800249f74b62272bbca2f8044aef27d2
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 635782326) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x127deebb80f7bca8bbc8f795e4f5dd67bac0038000), (unpackWindows 4 3 5 0x227202240020000), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 635782326) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 20524729357
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3fc03fe003fcf03efc0c8003e0c3f80ffd03f040f3d0cf30003000fc033f0003043032
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 20524745357
noncomputable def c1761tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bb480400000032010000b7b480539880f79648e6375be59004480f79648e6203de590044dd6f9644e62f5be592398bd6f964000003dda4000000001800000f5bda400005d6f6900112f5be591398dd6f964
noncomputable def c1761tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x331cdd6f8aecc72f5be2b889cdd6f8aecc720002278002000048e2272000227889cbd6f8ae4e620000e0b31c9ef2ac501120000e0b31cadf2ac500087bcaa9489cadf2ac522727bcab163988000382
noncomputable def c1761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585050789) c1761tll c1761tlr
noncomputable def c1761trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x139add6f5ca8e6af5bd72804add6f5ca012af5bd7293989eebcbe8e627baf2f939abd6f5ca8e62b7af2f8044adebcbe4e62b7af2f80025d6f4b6cc7203de2b80023d6f4b6000803dd2d80449eebcbe
noncomputable def c1761trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x331c9eeb7d700087badf5c89c9eeb7d72272b7adf5f31c8007bc70008b7adf5f31cadeb7d70008001ee9d3988007cde8e62001f37a39a80f75ca012a03dd72939a80f75ca0112001f37889c8007bc7
noncomputable def c1761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446752937418) c1761trl c1761trr
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591766976686) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3deeb7bd6f3dd6b7ac0038000), (unpackWindows 7 3 5 0x198e489cc7314e6202240020000), c1761t⟩
theorem c1761tll_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tll.values = true := by
  decide +kernel
theorem c1761tlr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlr.values = true := by
  decide +kernel
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585050789) c1761tll c1761tlr (by decide +kernel) c1761tll_closed c1761tlr_closed
theorem c1761trl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trl.values = true := by
  decide +kernel
theorem c1761trr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trr.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446752937418) c1761trl c1761trr (by decide +kernel) c1761trl_closed c1761trr_closed
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591766976686) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
