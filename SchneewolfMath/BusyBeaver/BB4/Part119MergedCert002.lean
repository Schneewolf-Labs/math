import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1763M : Machine 4 := unpackMachine4 20524641377
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ead20101120000e0800000032014ddf55d6171f77d57585c00007ab480537780f585c7dde03d617000055756900000000060000000f5690011203d6170044d57585c
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x255754b6226e7ac26faefbd5757aebbee03d5eb889bd5757ae000803d52d80021eb09a60008bac269889b800079e7dde0000e08002000048ebbee0001e7889b80f57ae
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337748095874) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x449eabbd64dde7aaef593778007bd67de755d57080448007bd67dde001ef59f7980f55c2012755d570804980f55c2226ebac26faefbaeb09be4de603d5709379d5755c2
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226ebaaeb3eefbaeabacf226e7aaeb3eefb9eabacf0008baaeb3c89b8007abfbbee001eafdf77aeabbd60112baaef59377aeabbd60008001ea9c0021eabacf
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162413976534) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228639627710) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80f55d567aac0038000), (unpackWindows 7 3 5 0x177dc89bbeef4dde02240020000), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337748095874) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162413976534) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228639627710) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 20588641397
noncomputable def c1764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1764tll c1764tlr
noncomputable def c1764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1764trl c1764trr
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1764t⟩
theorem c1764tll_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tll.values = true := by
  decide +kernel
theorem c1764tlr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tlr.values = true := by
  decide +kernel
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1764tll c1764tlr (by decide +kernel) c1764tll_closed c1764tlr_closed
theorem c1764trl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trl.values = true := by
  decide +kernel
theorem c1764trr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764trr.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1764trl c1764trr (by decide +kernel) c1764trl_closed c1764trr_closed
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 20652641397
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 20716641397
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f23fcbff203c8cf2f0c8f32fccbcf2
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 20780641397
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1767tll c1767tlr
noncomputable def c1767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cffefff830333fbcfe3cfbf3e03f83fe
noncomputable def c1767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff00fc33f3cfccff
noncomputable def c1767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1767trl c1767trr
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767trl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767trl.values = true := by
  decide +kernel
theorem c1767trr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767trr.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1767trl c1767trr (by decide +kernel) c1767trl_closed c1767trr_closed
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 20908641397
noncomputable def c1768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1768tll c1768tlr
noncomputable def c1768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tll.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tlr.values = true := by
  decide +kernel
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trl.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trr.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 20972641397
noncomputable def c1769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13f33fcc0004cccf3303f000c00f003303cc
noncomputable def c1769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c1769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1769tll c1769tlr
noncomputable def c1769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c1769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f030c3c30cfc0ff
noncomputable def c1769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1769trl c1769trr
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tll_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tll.values = true := by
  decide +kernel
theorem c1769tlr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tlr.values = true := by
  decide +kernel
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1769tll c1769tlr (by decide +kernel) c1769tll_closed c1769tlr_closed
theorem c1769trl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trl.values = true := by
  decide +kernel
theorem c1769trr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trr.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1769trl c1769trr (by decide +kernel) c1769trl_closed c1769trr_closed
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 21036641397
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcf23fcbff23ccbf3230cbc320cc8cf2
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff030c33f3cfccff
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 21100641397
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 21356641397
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 21420641397
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccffefff833333fbcfe3cfbf3e03f83fe
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 21548641397
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 21612641397
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 21676641397
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f23fcbff203c8cf2f0c8f32fccbcf2
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 21740641397
noncomputable def c1777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1777tll c1777tlr
noncomputable def c1777trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1777trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c1777tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1777trl c1777trr
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tll_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tll.values = true := by
  decide +kernel
theorem c1777tlr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tlr.values = true := by
  decide +kernel
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1777tll c1777tlr (by decide +kernel) c1777tll_closed c1777tlr_closed
theorem c1777trl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777trl.values = true := by
  decide +kernel
theorem c1777trr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777trr.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1777trl c1777trr (by decide +kernel) c1777trl_closed c1777trr_closed
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 20524705437
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8c320f04ccdf337c32
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfefcf80fe33f833e00f8c3ef0f8f3e
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe03ffcff
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 20524713437
noncomputable def c1779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc33f0f3c30f3c3cfcf3cf00fc3f3000c3c3003c3ff0
noncomputable def c1779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8f323f37fcd30c83c13337ffc0ff0ffc0307ccd
noncomputable def c1779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1779tll c1779tlr
noncomputable def c1779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0cf8f3efcf803e30f8ff233cbcf2ffcbc3e
noncomputable def c1779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffffe0ff8ffe0cfc0ff
noncomputable def c1779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1779trl c1779trr
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1779t⟩
theorem c1779tll_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tll.values = true := by
  decide +kernel
theorem c1779tlr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tlr.values = true := by
  decide +kernel
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1779tll c1779tlr (by decide +kernel) c1779tll_closed c1779tlr_closed
theorem c1779trl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779trl.values = true := by
  decide +kernel
theorem c1779trr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779trr.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1779trl c1779trr (by decide +kernel) c1779trl_closed c1779trr_closed
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 20524785437
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40c13ff3ffc0f04cfcf3f03f000c3c30f0f03fc
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe03fc0fe33f8c3ef0c803ef0fbcfe
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 20524793437
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f4c320f07ffc0304cfd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 20524665457
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff0ff000c03f0cfc3ff0
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f34fc1c3043c1cf07fc1
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f803eff34c32f0cb03e
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcffef3f83fecffbffe
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 20524673457
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ff00ff03f000c0cf0f3c0ff0
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff37ccd03043c133343cd
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1783tll c1783tlr
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfffcff0fff0ffc0fc0ff33fcffef3f83fe03f803e30fbc3e33fbffe
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 20524689457
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03fccff0f3c0cf333cfcf0ff00fc33f03cc00300cc3330fcc3ff0
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd33340cdc337ccd3f043c1cf04cc103070c1f307fc1
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfb33e3cfbc3ec0f8c3e0cfbff2f3c8ff2fcc8c32f0c8f3233c803e
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fffffb3fe3ffbcfec3f8cfe0ff80ff
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 20524705457
noncomputable def c1785tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10f04ffc00c03f00ff3ffc
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbc323f37fcd30c8cf2
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1785tll c1785tlr
noncomputable def c1785trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80fe33f8f3e30fbc3e0cfbf3e
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe03ffcff
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tll.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tlr.values = true := by
  decide +kernel
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785trl.values = true := by
  decide +kernel
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 20524713457
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c0d3ff3ffc0304cfcf3f03f000c00f003f03fc
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0c8f32fcc8fcdff34ccd3c37f0df334c32
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe03f8cfef3f833e3cf8c3effc803ef0fbf3e
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcffc3f00fcc3f0cfc0ff
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 20524785457
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4c3233f7cfd3ff7ffc03043fc00c03f03ff03c1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe03fccfef3fbc3e00f8c3e03f83fe
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 20524793457
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c803efff7cfd3ff4c320f07ffc03043fc00c03f03ff0cfd
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 20524641477
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c130cbc323ff3ffc00c03f00ff00c1
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 20524641497
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f83c130cbc323ff3ffc00c03f00ff00c1
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0ff33ffcff0ff8ffe03f8cfef3fbffe
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 20524641537
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c130cbc323ff3ffc00c03f00ff00c1
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 20524641577
noncomputable def c1792tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e0c3f8003e0c0cbf0323c0fbf3fc0030433fc000c003f03cff00fc1
noncomputable def c1792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3fffbfffe003fff3fe03ff833fefc3f803fe3cff83ffe
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1792t⟩
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  decide +kernel
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 20524641597
noncomputable def c1793tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804044ce338d44d5738ce351755ce338d4011203ce35135580f38d40000000060000000f3690000138cda4175580f38d4
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x226a03cd71aaba800079e000803cd2d80024e334b65d5e0000e08002000048e000119b480404480003824d5e0000e0889a800079e
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904257) c1793tll c1793tlr
noncomputable def c1793trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4d5719c6b393559e71ace5d5679c6b38044c671ace4d56001eb397558007ace226b38cd71aabace335c60112001eb380449e71ace
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aba80079bf226b19c66beabac6719af226a001e6fc89a9e719af0008001e69c0021e719a7000919c669eaba9e719af
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603573062350) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936282232262) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x271980f38ce279c40038000), (unpackWindows 7 3 5 0x155d489aaeab4d5602240020000), c1793t⟩
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  decide +kernel
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904257) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  decide +kernel
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603573062350) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936282232262) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 21804649257
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc3ef0c803e03f800d0f340c100c00cc0f04c32
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 21804649277
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccff00f8c3e03f83cd30c80c100c00cc0f07c32
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 21804649297
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fc0fe00f8c3e00fc3cd30c80c100c00cc0f07c32
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 21804649457
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0f343c1cf04fc103070c100c303003f0cc1
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff0fe03ff0ffc0f8c3e30cbc3200f80fe
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 22188657217
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x34fc1ff043c13307cc1cf040c100043013cc00300cc3330fcc30c1
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c32ff34032f0cb3cdf3343cdc33430dcc340cd3334fcd
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3f8f3e0cfb33efcf8c3e00fb03e3fc8cf2f3c83f2ffcbc3e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fff3c3c30c3c3fff83fecff8ffe030c0ff
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 22828657217
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c100040c1c304ff000c03f0cfc3ff0
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f340cd3f07fc100370cd
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3e30cbc3200fbc3e
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fc0f3cff8ffefffb0f3
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 21804689257
noncomputable def c1800tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c307f0c0304cc1cc33f300c3333000c03303cc0f0c
noncomputable def c1800tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323ccbfcdcf34fcd30c8ccdf3340cd3f07fc1c3343cd
noncomputable def c1800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1800tll c1800tlr
noncomputable def c1800trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0fe3cf833eccfbf3e30f803ec0f8ff233cbcf2ffcbc3e
noncomputable def c1800trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffffe03ff3fef3f83fe3ffb0ff
noncomputable def c1800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1800trl c1800trr
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1800t⟩
theorem c1800tll_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tll.values = true := by
  decide +kernel
theorem c1800tlr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tlr.values = true := by
  decide +kernel
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1800tll c1800tlr (by decide +kernel) c1800tll_closed c1800tlr_closed
theorem c1800trl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800trl.values = true := by
  decide +kernel
theorem c1800trr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800trr.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1800trl c1800trr (by decide +kernel) c1800trl_closed c1800trr_closed
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 21804689357
noncomputable def c1801tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc80400052cd20103b71cda9300edaf36a4cdcf6bcda93373dc736a4c03b67cda9300edda96a4cdcf76a5a9300001f366b8000000006000005a966b80000bcd9ae373d9f36a4c
noncomputable def c1801tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27b980f9b6d001d65e6db400700f9b6d76e79b52db67b9e6d4b6d76e603e6db5db9d2d4b6d9ee74b52db40006639711000003e5c440005239711001d4b52db400766d4b6d
noncomputable def c1801tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107794945) c1801tlll c1801tllr
noncomputable def c1801tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdcf67cda6bb73daf369aedcf60002678002000048e03b6000267b73dda969ae76e60000e0a7b9e639b6d01120000e0a7b9d239b6d9ee765e6db5db9d239b6d76e798e6db67b98000382
noncomputable def c1801tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x373dd9799c603b748e671b73d80f99c6dcf79b527180ed80f99c603b765e67180edd2d49c6dcf74b527180022f364b600096a592d80021f364b600091cd92d80ede6d49c6
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3796154673582) c1801tlrl c1801tlrr
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042753424237) c1801tll c1801tlr
noncomputable def c1801trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1139b5236a7b9e6d48da01134b52369db9c7365d29ee71cd974a7b9d2d48da76e6bcd9749db99f365d29ee67cd9749db9da965d203b798e671b73de6399c69ee76a5974a7b9af365d2
noncomputable def c1801trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27b9d2cbde676e79b2f79a7b98007de6001c001f799db98007de676e74b2f79a7b9d2398da011398e636a7b9d9798da9ee603e6368044d9798da011348e636a7b9e6398da
noncomputable def c1801trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388850906) c1801trll c1801trlr
noncomputable def c1801trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27b9c731de60008001f29c0074731de676e6bcc779a7b9af31de676e71cc7799db99f31de69ee67cc779a7b9da91de6001d6a47799db9da91de6001c7cc77980072f31de6
noncomputable def c1801trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x373daf31ccfdcf71cc733f73dda91ccf03b79b2f33f73de6cbccfdcf67cc733f73d8007ccf03b74b2f33c0024731ca700087cc729c0022f31ca703b6001f33f73dd2cbccf
noncomputable def c1801trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631839911) c1801trrl c1801trrr
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2729962159590) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3796166220230) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x331cd239b2f203e639b2f363e6d6a5b36a52d48e62bcc4f98da91cd974b2c0038000), (unpackWindows 7 3 5 0x1b9ec0edcf7376e600380020000), c1801t⟩
theorem c1801tlll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlll.values = true := by
  decide +kernel
theorem c1801tllr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tllr.values = true := by
  decide +kernel
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107794945) c1801tlll c1801tllr (by decide +kernel) c1801tlll_closed c1801tllr_closed
theorem c1801tlrl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlrl.values = true := by
  decide +kernel
theorem c1801tlrr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlrr.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3796154673582) c1801tlrl c1801tlrr (by decide +kernel) c1801tlrl_closed c1801tlrr_closed
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042753424237) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trll.values = true := by
  decide +kernel
theorem c1801trlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trlr.values = true := by
  decide +kernel
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388850906) c1801trll c1801trlr (by decide +kernel) c1801trll_closed c1801trlr_closed
theorem c1801trrl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trrl.values = true := by
  decide +kernel
theorem c1801trrr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trrr.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631839911) c1801trrl c1801trrr (by decide +kernel) c1801trrl_closed c1801trrr_closed
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2729962159590) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3796166220230) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 21804689457
noncomputable def c1802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c307f3c0304cc1ccf3f300cf333000c03303cc0f3c
noncomputable def c1802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323ccbfcdcf34fcd30c8ccdf3340cd3f07fc1c3343cd
noncomputable def c1802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1802tll c1802tlr
noncomputable def c1802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb0fe3cf833eccfbf3e30f803ec0f8ff233cbcf2ffcbc3e
noncomputable def c1802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffffe03ff3fef3f83fe3ffb0ff
noncomputable def c1802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1802trl c1802trr
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802tll_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tll.values = true := by
  decide +kernel
theorem c1802tlr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tlr.values = true := by
  decide +kernel
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1802tll c1802tlr (by decide +kernel) c1802tll_closed c1802tlr_closed
theorem c1802trl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trl.values = true := by
  decide +kernel
theorem c1802trr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802trr.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1802trl c1802trr (by decide +kernel) c1802trl_closed c1802trr_closed
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 21804689577
noncomputable def c1803tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x700fbb757767b8eed967d9ee3bb650001b8edc440006ecd201000003edc440076e3bb65ecfb1ddab33b3e9f76acc03bb1ddab3000047766b8000000006000001f766b803ba7ddab300000003201
noncomputable def c1803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xecfbb8ee7180ec9f765d6ecfa03ee71800247764b603ba03ee7180eeee3b9c6ecfa0002678002000048e03ba0002679dd980003829f6603eedd404480003829f660000e080021f764b6
noncomputable def c1803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2051250568053) c1803tll c1803tlr
noncomputable def c1803trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x77667dc7bba7d99f71eee9f66001fbb80070007eee7766001fbb80071f71eee7657b8ee36a79580fb8da0113b8ee36804480fb8da03b31dd975bb3cc7765d6765603ee36a795ee3b8da
noncomputable def c1803trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ba001f73fb3e8007dcf03b31dc76bc0ec9f71dafecf27dc76bfb3cc771daf00087dc769e7d9eed5cf60008001f69c0076ed5cf677671dc7bba7d9c771eee7767bb573d80024771da7
noncomputable def c1803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953963758) c1803trl c1803trr
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070722463190) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdc7603ee3bb1f768ee27dc40038000), (unpackWindows 9 3 5 0x767d03bbd9e40eccfb3776600380020000), c1803t⟩
theorem c1803tll_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tll.values = true := by
  decide +kernel
theorem c1803tlr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tlr.values = true := by
  decide +kernel
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2051250568053) c1803tll c1803tlr (by decide +kernel) c1803tll_closed c1803tlr_closed
theorem c1803trl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trl.values = true := by
  decide +kernel
theorem c1803trr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803trr.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953963758) c1803trl c1803trr (by decide +kernel) c1803trl_closed c1803trr_closed
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070722463190) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 22188697217
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0d0c040c100c033000043c1
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83323ccbf3200c8c320f34fcdff37c32
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e00f8c3e0fc8ff2ffcbc3e
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff030c3c30ff8ffefff80ff
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 22828697217
noncomputable def c1805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c3400d3037c0d0c040c100c03f000043c1
noncomputable def c1805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c83323ccbf3200c8c320f34fcdff37c32
noncomputable def c1805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1805tll c1805tlr
noncomputable def c1805trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f833e3cfbf3e00f8c3e0fc8ff2ffcbc3e
noncomputable def c1805trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff03cc3f30ff8ffefff80ff
noncomputable def c1805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1805trl c1805trr
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805tll_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tll.values = true := by
  decide +kernel
theorem c1805tlr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tlr.values = true := by
  decide +kernel
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1805tll c1805tlr (by decide +kernel) c1805tll_closed c1805tlr_closed
theorem c1805trl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805trl.values = true := by
  decide +kernel
theorem c1805trr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805trr.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1805trl c1805trr (by decide +kernel) c1805trl_closed c1805trr_closed
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 22188705217
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff343c100c033003043cd
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf20cc8f32fccbcf2
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1806tll c1806tlr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c1806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff80c303ffcff
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806trl.values = true := by
  decide +kernel
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806trr.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 22828705217
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff343c100c03f003043cd
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffc8cf20cc8f32fccbcf2
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff80f303ffcff
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 22188713217
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f340cd00c00c10f04ccd
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200f8cf2f0c8f32fccbcf2
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe0cf8f3efcf8cfe
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 22828713217
noncomputable def c1809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcd0f040cd00c00f00304ccd
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200f8cf2f0c8f32fccbcf2
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1809tll c1809tlr
noncomputable def c1809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe0cf8f3efcf8cfe
noncomputable def c1809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1809t⟩
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  decide +kernel
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trl.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trr.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 21804729277
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdcf04fc10ff70c100c0ccc03043c1
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc3f80ffc3fcc3ef0c803ec0f80fe
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 21804729297
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff73c13f043fdc304cc100c0ccc03043c1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff03f03ff0ff30f80fef0c803ec0fb0fe
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 21804769377
noncomputable def c1812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xece203eefd400700fbbf5226203eefd400000fb7110000000c8040006eed201000175edc45dd9af77a448f667dde910044af77a4401127dde910000000018000007dddae00002f776b877667dde9123d9af77a44
noncomputable def c1812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x131eaf779ae9c7a7dde6b80eeaf779ae03ba7dde6ba71e800099e0009bbd329931e9f779ae03ba000267a3d98000382000800012380448000382226375eefd7b38dd7bbf577660000e0931e800099e
noncomputable def c1812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1977072629) c1812tll c1812tlr
noncomputable def c1812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44dd7b8de776603ee37a3d980fb8de8f72bddd74804caf775d27772bddd74804480fb8de77727ddd74a71eeef4cce01327ddd7480eeeef4cce00087ddd2d80022f774b64c7bbbd333a3dc9f775d2
noncomputable def c1812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x271eeeebde703bbbbaf79d31eeeebde79c7a001f73c0ee8007dcf4c7a001f73c0026eebde7ece3bbafbb80076eebeee2263bbafbb88988007eee8f6775ee3780070007eeeece2001fbb80020007da7
noncomputable def c1812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2051347560670) c1812trl c1812trr
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2688296647086) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175ec07daf773eefbbac0038000), (unpackWindows 11 3 5 0x138f531e81dd8f66eecfb389131001c02240020000), c1812t⟩
theorem c1812tll_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tll.values = true := by
  decide +kernel
theorem c1812tlr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tlr.values = true := by
  decide +kernel
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1977072629) c1812tll c1812tlr (by decide +kernel) c1812tll_closed c1812tlr_closed
theorem c1812trl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trl.values = true := by
  decide +kernel
theorem c1812trr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812trr.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2051347560670) c1812trl c1812trr (by decide +kernel) c1812trl_closed c1812trr_closed
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2688296647086) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 21804769577
noncomputable def c1813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x700fbbf50000000c8040006eed201000003edc449959f77ac4000000006000001f776b801127ddeb133959f77ac4
noncomputable def c1813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c7a00026780ee800099e4c7a000267a3d98000382cae203eefd4044800038277660000e08002000048e
noncomputable def c1813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590693252085) c1813tll c1813tlr
noncomputable def c1813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11203ee37899c9f775d6ce727ddd7580021f774b60133bbd72b899ceef5caece73bbd72b804c9f775d6
noncomputable def c1813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c7a001f73c0ee8007dcf4c7a001f73f2b88007eeece5603ee3780070007eee2262001fbb80020007da7
noncomputable def c1813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 658607421662) c1813trl c1813trr
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 653221030) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67ddc0038000), (unpackWindows 14 3 5 0x171ea63d03bb9ce499c8099cae244c4007672b265602240020000), c1813t⟩
theorem c1813tll_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tll.values = true := by
  decide +kernel
theorem c1813tlr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tlr.values = true := by
  decide +kernel
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590693252085) c1813tll c1813tlr (by decide +kernel) c1813tll_closed c1813tlr_closed
theorem c1813trl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trl.values = true := by
  decide +kernel
theorem c1813trr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trr.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 658607421662) c1813trl c1813trr (by decide +kernel) c1813trl_closed c1813trr_closed
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 653221030) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 21804769597
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf971100017ae5c44000000320176d75cdeb123b5d737ac400019bb4805db59f37ac48ed67cdeb1000057376b8000000006000001f376b801127cdeb10044d737ac4
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x171d800099e00087cdd2d80ed800099e8ee60000e08002000048e4c76000267b6b8deb9bed01120000e080075eb9bed226203e6fb76b880f9bed22637ae6fb5db98000382
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1880071149) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23b5deb98de001c001f798044deb98de76d603e637a3b580f98de76d77ae637931dd7375d65c775cdd75971d9f375d603b67cdd75931d9f375d603b75cdd75804480f98de
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c76001f33d71d8007ccf4c779bd72bd71de6f5caf03b6001f33c0020007ca700099bd729c898e6f5de6dae2001f79800766f5de6dae39bd77980ede6f5caf
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590692253158) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 628323510) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17ae407cd7373e6f9bd40038000), (unpackWindows 11 3 5 0xb8ed31d81dbdae244c4007476b76d602240020000), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1880071149) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590692253158) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 628323510) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 22188785217
noncomputable def c1815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43c100c033003043fd
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8ff2ffcbcf23ccbf3233c83f2
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1815tll c1815tlr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c1815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83c303ffcff
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1815t⟩
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tll.values = true := by
  decide +kernel
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tlr.values = true := by
  decide +kernel
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815trl.values = true := by
  decide +kernel
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815trr.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 22828785217
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200fbffd30cbc320f043fd00c03f00304ffd
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe0fcc0fff3f83fef0f80fe33f8ffe
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 22188793217
noncomputable def c1817tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43c100c033003043fd
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbcf23ccbf3233c8ff2
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1817tll c1817tlr
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0f0c0fff3fcffef3f83fe03f833e3cfbf3e33fbffe
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1817t⟩
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tll.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlr.values = true := by
  decide +kernel
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 22828793217
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e30cbc3200f83fd3ff40c100c03f00f07ffd
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0fcc3fe33fbcfe3ff80ff
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 23148641337
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff00f83f23fc833e3cc80c130c80cc00c03300f30cf2
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 23148641537
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f8c32f0c83f20ff00c100c03f003f03c1
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 23212689217
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff00f83f23fc833e3cc83cd30c80c100c03300334cf2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 23212769217
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f8c32f0c83f20f040fd00c03f003043fd
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3c303fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 23468641217
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33e3fc803e0f0cf3233c80c100c033030c83f2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 23788641297
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fc03e0fcc0ff0fc8c3233c8fcc00c0ccc0304ff2
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 23788641337
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff00f83f23fc833e3cc80c130c8ccc00c030c3f30cf2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1826M : Machine 4 := unpackMachine4 23788641497
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f200fbc3e0304c3200c0cfc3ff3c32
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03fccfff3fc3f30ff8ffefffbc3f
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 23788641537
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f83c130cbc320ff0ffc00c03f033f00c1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe0fcc0fff3f83fef0f80fe33f8ffe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 24108641217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83f200f8c3e0f04c3200c03f00307c32
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcc0ff33fcffe33fbcfe0ffbffe
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 24172641217
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc803e30f8c3200c00c10f07c32
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcc0ff33fcffe33fbcfe0ffbffe
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 24428641337
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf8ff200f83c33cc80c130c80cc00c03300f30cf2
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 24428641537
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c803e30f80c10f040fc00c03f00ff0c32
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c3f3f83fe3ff80ff
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 24492689217
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf8ff200f83c33cc83cd30c80c100c03300334cf2
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 24492769217
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c803e30f80fd0ff40c100c03f00f04c32
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c3f3f83fe3ff80ff
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 24748641217
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff00f833e0f0cf3233c80c100c033030c8ff2
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 25068641337
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0cf8ff200f83f33cc80c130c8ccc00c030c3f30cf2
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 25068641497
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fccc3200f8ffc00c0cfc0307c3f
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 25068641537
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e30cbc3200f8ffc0304cfc00c03f00ff03c1
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0fcc3fe33fbcfe3ff80ff
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 25388641217
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f803e30fbc3e0f04c3200c03f00307c32
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff0ff8ffefff8cff
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 25452641217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3ef0f80fe30cbc3200c00c10f0403e
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff0ff8ffefff8cff
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
