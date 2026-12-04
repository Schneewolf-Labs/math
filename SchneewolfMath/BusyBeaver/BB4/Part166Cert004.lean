import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c464M : Machine 4 := unpackMachine4 3039508817
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc4c0f13c3c4c3f10ccc43f31000c003f0030c400f1
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f43c3dcf0f7fc3dcc0f7f03d33fc4fff10c0f40c3d
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33800f200338c0ce0fff73ffd0cff733fdfcff7fffd
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0f030fc0c330f3ff3803033cf380fce33f383303
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0x3c3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4317908817
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c7f3000c03303cc0031
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d03c7cf1ffc7c3d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c465tll c465tlr
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3ffce0f38fce0c0cccecf080cec30bcfdfff40c20f0bcce
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 4319508817
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc7ff000c03f03fc0031
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4f3dfcf4c3df3c43f1ffc7c3d
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3383f2cfc80f20ff4ffdfff70f2
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ffcef3383ce3f38303
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 5596948817
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f7f3103c4cf1f0c433100c003130c4f31
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3c0c3c30c30f333bcce3cf7f3d0338303
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 8156948837
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c7c3100c4c313cc400c303033000c3030ccc3c0c
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff3383030c3ff3d033bc3df3c4c3d3cf4cce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 8156948857
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f400f10c3c4f0f1030c40331000c00c30030303331
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf0ce00c0c030fff0f400cefc0f43c3d3f0f430ce
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 8156948897
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4c3d3cc7f3103c403130c4c0c00c000cf033c31
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0c0f3030c3fcce000c0ce3cf7f3d333b003
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 8156948937
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7c313cc7f31f03003100c000c3030c31
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c3030c3cf0f0338ccef0f4f3dfcf7cce
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 8156948997
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f13cc7f31f3c403130c4c0c00c000cf033c31
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c0030c0cccefcf40cef33800f
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 8156949057
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7c313cc7f31f0f003100c003c30f0c31
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c3030c3cf0f0338ccef0f4f3dfcf7cce
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 8156949137
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f00fc33f003c00c00f00fc0c3c
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf13cc7f3103c4c313ff3ffc00c7c31
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3dffc4c3df0f7f3d
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c0c30f3c3cfce333bcce0f3bfce
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 8156949157
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c330f003383c3dff0f4f0ce0c0f400f13c3c40c31000c00c3c0ccc7f03d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 8156949197
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c7f3103c433130c7c313cc7f3c0cf0f3c30f00300cc003cf0f0031
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3c0c30c3ff0ff3380ce3338f3d30f7c3dfcf4303
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 9437908817
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f7f3103c7cf130c7c3100c033000c4f31
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c3030c3cf0f0338cce3cf7f3d030bcce
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 9439508817
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3dffc7cf10fc403dfcc7c313cc403100c03f030c40f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0fff383ce3f3830333380f20338ffd33f7cfdfff7cce
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 10716948817
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166c5322a4002a98a9992ce20001e9405980098a90000c518a04002800048d00000000600000000328100009518a04002812a999
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d6207aaac4b38a98aab18d62a62aac4b3881eaab1ac6af5322a671a800f8a9ac6ac5322a4059bd4c8a99c6af5322a6b1a800f8a9
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687224826025) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166003d518059bd4c5469c6af53151ab1abd4c5460166c53151a71ab14c54600000025458000314c5160000f53145ab1ab14c546
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x235881ea6572ce2a62995e358a98a6572ce207a995c002a98a64fac6a003d518000012a3030000a628c0c00281ea64f
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687173195078) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428938225597) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ef5318a601ea531404a80048000), (unpackWindows 7 3 5 0x158d671a80b38d6259c40028000), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687224826025) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687173195078) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428938225597) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 11996948817
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf40f1f3c4c3df0c4f3100c003130c7f31
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f000c3030338ccef33800f
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 14556948817
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303dfc0f4f3f1003c4f0f13ffc40c310ccc4f3f0000c0f0f03ffc03f31
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc030303f38ffce03c0c00ce3c3383ffd0cff7f3fdffff4f3ce
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15836948817
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf1f0c4f3100c003130c7f31
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfccce3cf7f3d033bcce
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 18396948817
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333d3f3c4303dfc0f400f1000c00c310ccc4f0f1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcf0c33f30cfcce00338f0ce033380303
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 20956948837
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c40f0c033300ff0000c000f000fc0030c
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f40ff13ffc403f10fcc400f13c3c4f3f1
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c484tll c484tlr
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0f030ccfcffce3cf380fce00c0cf0ceffff400cefcff430fdfc3f433fd0fff403ce
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 20956948897
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3dfc0f7f33d3cfc4fcf100fc4303d003c433310fcc40ccc000c00cf0030c4f0f1
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f00cfc030303c0c333f00f38f0ce3f33bfcfdfc3f43cfd00338f3ce
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 20956948937
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf03030c3c3000c00c033003c0c0c
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf13cc7f3103c4c313333ccc00c7c31
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3dffc4c3df0f7f3d
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcfce333bcce0f3bfce
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20956948957
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10ccc43f31003c40c31000c00cf0033300331
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf4f03dfc0f4f3f10f3c4fcf100fc4303d
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ceff3f400ce0c33bf0fd3fcf7ff3d0c3f43cfd
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc033f0ccfc03033f33803ce3cf380f03
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 20956948997
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f7cf1fcc40f10fc7c3100c4c31333003003c00ccf330f31
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3fff383ce3f38303333bffd033bcfdfcf4cfd3ff7cce
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20956949037
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf13cc7f3103c4c3133f3cfc00c7c31
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff4f3dffc4c3df0f7f3d
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c0c33f3cfcfce333bcce0f3bfce
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 20956949057
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7ff130f7cf1fcc40f10fc7c3100c4c3133f003003c00fcf3f0f31
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3fff383ce3f38303333bffd033bcfdfcf4cfd3ff7cce
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 20956949077
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c31f0c4cfc00c00f003f3cfc
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7ff103c7cf10fc4c3d
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefc380ce333bc0e3ff7ffd3038f0e
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f3f3bfce0c0cc3f
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 20956949097
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4cfc00c00f003f3cfc
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f43f1fcc40f1f3c7ff1
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c492tll c492tlr
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3fff38303f0fc3ce333bccefff4cfdf3f4ffd0338fce
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 20956949137
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f3130c7c313cc40f1
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338ffdfff4cfdf0f4f3dfcf7cfd
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfffcef3383ce3f38303
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 20956949157
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03dfccf4f3f13f3c403f10c0f43f31003c40c31000c00cfc0ccc4f0f1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc030300f38f3ce03c0c00ce3c3383cfd0c3f7f0fdff3f4fcce
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 20956949197
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1fcc40f1f0c43313cc4cf1
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bffd0338cce33f7cfdf0f4f3dfcf4ffd
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcfff0f0c33f3f3bfce0c0cf3f
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 22237908817
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f7cf1ffc7c3dfcc7c313cc403100c033030c40f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0c0cfceff3833ff3380ce333bffd33f7cfd0f083ce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 22239508817
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3dffc7cf10fc4c3dfcc7c313cc403100c03f030c40f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3fff383ce3f3830333383f20338ffd33f7cfdfff7cce
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 23516948817
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3f33803033c33bf33d003380cce0c0f4f0f13f3c43331000c00c31003c7f03d
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 24796948817
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc7c3100c003130c4331
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f4f3dfcf4c3df3c4ff1ffc7c3d
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030cfce0338ccef33bfce
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 8221268817
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c030f00338fc3d0300830ce3c0f430f10c0f40331000c00c30003c43c3d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 21021268817
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33d3fcf4303d00fc433f13c0f400f10c3c40331000c00cf003cc43cf1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc030300f3833ce03c0c00ce0c338fcfd3c3f43cfd030083cce
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 542708837
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c303f0c3cc03f30c03c03c30c0cc03030000c30030c30c03330
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f133fc400f1303c4ccf133c3030cc30030cc0c30c303ccc
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff40032033f73cfdccff73f3d003f73c3dcc0f43c3dcccf730fd
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0ccfce0000c030330338ccce00fc80c0e00338c3ce
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 542708877
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf4ccc00c0c303cc00f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c003300f30e0fc800ec0380ce
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 733108857
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310f3003130c400c00c0cf03fc00cc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c203383fd00f4c3d03f40c2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 733109057
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383330f083fd3ff40ce30f43fc03c4ff000c0cf003f0cfd
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 4573588817
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c333033c3ce00380ce00cc3fd30f40fd3fc003030c0cf003c43c2
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 5853588817
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc3c2033833303f40f130f4cf000c0c303fc03fd
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 17373588817
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc233083c2cf08ffdc3f43fdcff4c02
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f3b0330ccc3ce033b0ce333b3ce
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 8414068817
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4ff130f7c3d0cc40f100c0cf03fc0cf1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3338fce0ccc3c2f3f43fdfff40ce
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 21214068817
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4f3d0fc4ff130f433103c4cf000c00f03fc0cf1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33383ce3f3bffd0f083fd33f7cfd3ff40ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 734708837
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303fd0c0f403fd003c4f3ccfcf3300f10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c333c0cccc333c033bfff2003380333cffcbcff20ffcb0ff2f0ff40ff233fc8fff2
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 734708857
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c730313c0c7f0313c33033cc000c030f0fc033c031
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf33f203fc800ce3c3cbf0f20c0f4c0fd00ff433f2
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 734708877
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce30cc333033b0ce3ff43f2c0383ce
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 4575188817
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40f130f4cfdf3c0ff000c3c3033c3ff0
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3333cccccf0f3b3cec0380cec338c33
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 5855188817
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4303d003f700fdcc3c000f1000c030300c3c300f1
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc80ff2c3fc8cff2c0fc8c3f230ff7c3fd00fcbc3f2
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccf003300ccf03330033b00cecffc8fff2fffc80033
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cfc003cc00f3033f30cf
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 17375188817
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf038ff2ffcbcf2f0c8cf20fcbcfd30f4cfd3fc0030f0c0cf003c43fd
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffc330cccfcef3383ceff3bc3f
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 735988837
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x120037741339b77dc449ce6ddf71131650000b3400000000602cab00001800012ddf7070099b77dc44
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb29e0001a340000003281000a0001a3533c01bbb744e2c00355b278b000d56c027006eedd273c01bbb74
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395574357456) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cf0ddf636b165000da3e0270ddf6368000377d3824e2c06efb3678b01bbecdc594000df64000000da16
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce7bec678c099efb19e34ce7bec678e78b01b49ab0001be9d20c00001b44834e2c06d26ac004efb19e3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696223906010) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1818277) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x6efa06ec0068000), (unpackWindows 11 3 5 0x139e133c01389e2c9c5a739a67302678b280048000), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395574357456) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696223906010) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1818277) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 735988877
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fcf3ce30cc333033b0ce3ff43f2c0383ce
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 4637908817
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0cefcf40c23338c3df0f40f100c033033c4f3d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4639508817
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd33c43f100c03f003c4ff1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f38fce0ccc0cefff40f20fc8cce
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 8476948817
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ff3d0338cce30f7c3d00c00f133c4f3d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 9757908817
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100f7f3103c4cf130c7c3100c033000c4f31
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0ccc30f03080cef0f4f3dfcf4cce
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 9759508817
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f4ff1f3c43f1ffc40f13cc7f3130c40300fc0031f0c4cf1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3ffce0f38fce0ccccce03c80ce3ff7f3d33f7cfdfff7cce
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 11037908817
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f00080ce333bc3d3cf4cf100c00f130f7f3d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 11039508817
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d33c43f100c00f003c4ff1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c3ce3f3833300c80cef3f4ffdfff4cce
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 14877908817
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4ff130f7c3d3fc00f100c033033c0cf1
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce0ccc3c2f3f43fdfff40ce
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 14879508817
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f43f13fc4c3d3fc00f100c0cf00fc0cf1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce3f383330fc80ce0ff4ffdfff4cce
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 14879988817
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd03c4cf100c0cf03fc0ff1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfce0ccc3f30338cce3ff7ffd0fc83ce
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 21276948817
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d33c43f100c00f003c4ff1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f38fce0ccc0cef3f4ffdfff4cce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 22556948817
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cfff3d0338cce30f7c3d00c00f133c4f3d
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 23837908817
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfc0cefcf40c23338c3df0f40f100c033033c4f3d
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 23839508817
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4c3df0f4f3d33c43f100c03f003c4ff1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce3f3833303c80cef3f4ffdfff4cce
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 861108837
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc333033b0ceccccc3d33080f100c300cc3c7cc2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 861108857
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf0cef3080ce0cccc3d03c70f130c4030c030031f0c4cc2
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 861108877
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc0cec33b3333308c3d00080f100c300cc3c7cc2
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 861108937
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383333308f3d03f43c203c730c033033000c0c30c030c3d
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 861108957
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f4cc2033bc3100c300c30c40f1
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 861109037
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f430c2f03f4303d303f430fdf03f3303c303f0f030000c33030300f000f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f3300ccc0f33cfccc03ce30f3bf3c2ccf08f3c20033bc3ce
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 861109057
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33c33bcc2033833330f40f1c3c4c3100c303cf0c4cc2
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 861109137
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfc203383ce3ff4cc230f4cfd0ff43c2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 861109177
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333080ce03c4030c0f0c3d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 861268817
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333080cec0f403003c4c3d
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 2141588817
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33c03f333c3383333ccccc2f30b0f100c00f130f40ce
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 8541588817
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc3c0cf0ccc3c2033b00f03f4c3d3cf433000c0c3003c4cc2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21341588817
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd3fc00f100c0cf00fc03f1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f383330f08fc2033b03f
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 861908857
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333080ce03c40300c30c3d
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 8542068817
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3338333330bf3d03080ce0cf4c3df0f40f100c033133c4f3d
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 21342068817
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4cf10fc433100c00f003c4ff1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33383ce3f38cc23f0bffdf3f4ffd03080ce
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 862708857
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccf0cef3c80ce0cccc3d03c70f130c4030f033031f0c4cf2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 862708937
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f4cf2033bc0c00c000c30300f1
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 862708957
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333c80ce03c4030f030c3d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 862709057
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccf203380f100c3c3cf0c4c3d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 862709137
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0ce0f38cf230f4cfd3ff4ff2
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 862709157
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0cccff23ff4cf203380f130f7cfc00c3c3cfff0cfd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 8542868817
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3ccf20338ccef0f4f3d00c00f130f7f3d
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21342868817
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4f3dfcf4cfd0fc4c3d00c00f003c7c3d
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f38fce0ccc0cefff4cf23fc8cce
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 2204948877
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xf70000966e00000000096163de4e000008260000700135de1000fb000094d50001b001294d50000002535de101efb0000048d0000000003281000050000048d000f800009ab0000000000018001ef20000018001ef2000097240001800129ab0000f700003dc9
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x70012cc5f01ef2000105bb3de4b00000bc30000700009bb3000f700000927000f7001299270000702529bb3000004a52c383bc97700000383000000012c3835dce700000383000000252966e39ce700000383b9ce70000038392ee700000383000000252cc1f
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065989230) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2529001290000900000), (unpackWindows 10 4 5 0xbc977000f701ef23de4b92ee75dce7b9ce739ce70000700000), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 3) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 3) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 3) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065989230) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 2204948937
noncomputable def c558tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30f0cc0f330f3cc3cc30000c3c0303c0c0fc30
noncomputable def c558tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0f0fc00ff033fc003f0f03c0ccf0f33c0c3f0
noncomputable def c558tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c558tlll c558tllr
noncomputable def c558tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1f0f33cfcc003c7c0ccf3033c30cf3c33cccc
noncomputable def c558tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc3d0c0f7f03d0f0f43ff10cfc4f3f103fc4fff1
noncomputable def c558tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c558tlrl c558tlrr
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c558tll c558tlr
noncomputable def c558trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fd3f3f7fcfd0cff7f0fdffcf430fd3c3f43cfd
noncomputable def c558trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ce3f33803ce0cf3800ce0fff4fffdffff4f0ce
noncomputable def c558trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c558trll c558trlr
noncomputable def c558trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0f3cc33f30ffcc0f330ff38ffce00ccc30f3
noncomputable def c558trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf3c33cfccf3cf3c3f0f0cc3cf30f03c3cff0f
noncomputable def c558trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c558trrl c558trrr
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c558t⟩
theorem c558tlll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlll.values = true := by
  decide +kernel
theorem c558tllr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tllr.values = true := by
  decide +kernel
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c558tlll c558tllr (by decide +kernel) c558tlll_closed c558tllr_closed
theorem c558tlrl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlrl.values = true := by
  decide +kernel
theorem c558tlrr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlrr.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c558tlrl c558tlrr (by decide +kernel) c558tlrl_closed c558tlrr_closed
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trll.values = true := by
  decide +kernel
theorem c558trlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trlr.values = true := by
  decide +kernel
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c558trll c558trlr (by decide +kernel) c558trll_closed c558trlr_closed
theorem c558trrl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trrl.values = true := by
  decide +kernel
theorem c558trrr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trrr.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c558trrl c558trrr (by decide +kernel) c558trrl_closed c558trrr_closed
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 2204949077
noncomputable def c559tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xaed80099ae0cad80099ae000304b166a8ab100097ac44b780097ac489400002e38bd400002e380000000060026400000600aa9800006000e680095280
noncomputable def c559tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xab100097b644b7a9c9e34cab12cc9e34c4b7acc9e34cab118c9e34c4b798c9e34c4bb24d3df00aae84d9df004bb04d9df00ab129c9e34c
noncomputable def c559tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11745205935872) c559tllll c559tlllr
noncomputable def c559tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x89804b1c770bd804b1c7700eb2cc97f68aedacc97f68cadacc97f680eb29c97f68aeda9c97f680eb18c97f68aed98c97f68cad98c97f68cada9c97f68
noncomputable def c559tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x29ef2a312664000120daabc000120d00018b32a3100324d3df9800000030a01bd824d3c77089804d9c770bd804d9c7700014000120d
noncomputable def c559tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9449545910128) c559tllrl c559tllrr
noncomputable def c559tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5186173631332) c559tlll c559tllr
noncomputable def c559tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x4b964bf96d9ab5c4cd96d9001e4bf6ab100544b192cdab5e4bf96d9af540035e99cb540035e9989a40003e5dbda40003e5d001c4a946690e8c00962a5
noncomputable def c559tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xcb2e9c9a6fdcb2d8c9a6fd0ed69c9a6fdaf2e9c9a6fdcb56cef9ee90ed58c9a6fdaf569ef9ee9cb569ef9ee9af56cef9ee9af2d8c9a6fd
noncomputable def c559tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5193769785049) c559tlrll c559tlrlr
noncomputable def c559tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x4b7a9e3d381ab12ce3d381ab118e3d3814b798e3d381ab129e3d381cb2c009b335ab10017d341af2ecc9a6fdcb2ecc9a6fdaf2c009b3354b78017d341
noncomputable def c559tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b1e4d393bd0e969ef8fb10e96cef8fb100564d393bdbda64d3d78d89a44d9d78d89a44b1d78dbda44b1d78d89a64d3d78dbda44d9d78d
noncomputable def c559tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5186926138241) c559tlrrl c559tlrrr
noncomputable def c559tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1019732403965) c559tlrl c559tlrr
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982473978433) c559tll c559tlr
noncomputable def c559trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xaf5400970becb5400970be00029c938560e4c0094066001c4b1548e88f40001c26bcf40001c264b1c4d993bdab3c4d993bd0000009141600018c93856
noncomputable def c559trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b964d3812e89c44d9b926bdc44d9b926ab5e4d3812ebdc44b1b92689c64d3b9260e969c9b51e0e96cc9b51e89c44b1b926bdc64d3b926
noncomputable def c559trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8134053078) c559trlll c559trllr
noncomputable def c559trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xab129eb85a64b7a9eb85a64b7801f85a6ab118eb85a64b798eb85a6af56cc9b53ecb56cc9b53e4b944d9812eaf569c9b53ecb569c9b53eab1001f85a6
noncomputable def c559trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1e9c94a73001c009262b001c4a0344f001d8c94a7300018aa181f00029e6181f4b7aceb85a6000048a0e03000249c0e030e4c0002027
noncomputable def c559trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11756079121830) c559trlrl c559trlrr
noncomputable def c559trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11775807947054) c559trll c559trlr
noncomputable def c559trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xab5e9ebab0b4b969ebab0b4b9401fab0bab5d8ebab0b4b958ebab0bab1000ea0f74b7800ea0f7af540004c7fcb540004c7f001e4da5897ab5c01fab0b
noncomputable def c559trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b944b86d570e964d3bd270e944d9bd27ab5c4b86d57af575c2af13cb575c2af134b96cebab0baf54fc2af13cb54fc2af130e944b1bd27
noncomputable def c559trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11776480226059) c559trrll c559trrlr
noncomputable def c559trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xaf544b189af0e975c2cb7b0e969c0d9970e96cc0d997af56cc0755fcb56cc0755f4b964da6d57af569c0755fcb569c0755f0e94fc2cb7b
noncomputable def c559trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b7acdcc1c7ab129dcc1c74b7a9dcc1c7ab12cdcc1c7cb544d989afab118dcc1c7af564d389afcb564d389afaf544d989af4b798dcc1c7
noncomputable def c559trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13972681099695) c559trrrl c559trrrr
noncomputable def c559trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11776344878423) c559trrl c559trrr
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8267582067) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11767754494909) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0xb3ae9eb63ac4d9934ecc9a7258c912c401f0024000), (unpackWindows 10 2 7 0x4b952deab5f2d5af56ac40e94393001c000), c559t⟩
theorem c559tllll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tllll.values = true := by
  decide +kernel
theorem c559tlllr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlllr.values = true := by
  decide +kernel
theorem c559tlll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11745205935872) c559tllll c559tlllr (by decide +kernel) c559tllll_closed c559tlllr_closed
theorem c559tllrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tllrl.values = true := by
  decide +kernel
theorem c559tllrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tllrr.values = true := by
  decide +kernel
theorem c559tllr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9449545910128) c559tllrl c559tllrr (by decide +kernel) c559tllrl_closed c559tllrr_closed
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5186173631332) c559tlll c559tllr (by decide +kernel) c559tlll_closed c559tllr_closed
theorem c559tlrll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrll.values = true := by
  decide +kernel
theorem c559tlrlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrlr.values = true := by
  decide +kernel
theorem c559tlrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5193769785049) c559tlrll c559tlrlr (by decide +kernel) c559tlrll_closed c559tlrlr_closed
theorem c559tlrrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrrl.values = true := by
  decide +kernel
theorem c559tlrrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrrr.values = true := by
  decide +kernel
theorem c559tlrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5186926138241) c559tlrrl c559tlrrr (by decide +kernel) c559tlrrl_closed c559tlrrr_closed
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1019732403965) c559tlrl c559tlrr (by decide +kernel) c559tlrl_closed c559tlrr_closed
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982473978433) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trlll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trlll.values = true := by
  decide +kernel
theorem c559trllr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trllr.values = true := by
  decide +kernel
theorem c559trll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8134053078) c559trlll c559trllr (by decide +kernel) c559trlll_closed c559trllr_closed
theorem c559trlrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trlrl.values = true := by
  decide +kernel
theorem c559trlrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trlrr.values = true := by
  decide +kernel
theorem c559trlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11756079121830) c559trlrl c559trlrr (by decide +kernel) c559trlrl_closed c559trlrr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11775807947054) c559trll c559trlr (by decide +kernel) c559trll_closed c559trlr_closed
theorem c559trrll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrll.values = true := by
  decide +kernel
theorem c559trrlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrlr.values = true := by
  decide +kernel
theorem c559trrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11776480226059) c559trrll c559trrlr (by decide +kernel) c559trrll_closed c559trrlr_closed
theorem c559trrrl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrrl.values = true := by
  decide +kernel
theorem c559trrrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrrr.values = true := by
  decide +kernel
theorem c559trrr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13972681099695) c559trrrl c559trrrr (by decide +kernel) c559trrrl_closed c559trrrr_closed
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11776344878423) c559trrl c559trrr (by decide +kernel) c559trrl_closed c559trrr_closed
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8267582067) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11767754494909) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
