import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1745M : Machine 4 := unpackMachine4 717829337
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0003300cf0c0f3000c303030c0cf0
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13330fcc0c3330c3c300f1
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038f02fc08c0ecf343023337ccd0f37302
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf033cc38f0efc3b333
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 717829357
noncomputable def c1746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3330fccf03300c3030f0c3fc0f3033c0c3000c3030f0c000c
noncomputable def c1746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc340cdf03700d303430df3c70f133c7c31c0c4c3103c400d
noncomputable def c1746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1746tll c1746tlr
noncomputable def c1746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e3c08302cc0bf023008002c0083cd3337ccdcf37c02
noncomputable def c1746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f30ccf333c3cff0e00cf30ef03830e3c3b033
noncomputable def c1746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1746trl c1746trr
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746tll_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tll.values = true := by
  decide +kernel
theorem c1746tlr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tlr.values = true := by
  decide +kernel
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1746tll c1746tlr (by decide +kernel) c1746tll_closed c1746tlr_closed
theorem c1746trl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746trl.values = true := by
  decide +kernel
theorem c1746trr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746trr.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1746trl c1746trr (by decide +kernel) c1746trl_closed c1746trr_closed
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 717829377
noncomputable def c1747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c003300c3030f3033c0c3000c3030f0c0ff0
noncomputable def c1747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370cd3337ccd33c7cf13f300f1c3c40cd
noncomputable def c1747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1747tll c1747tlr
noncomputable def c1747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bf02003b00e0c0b302c008c02f008f02
noncomputable def c1747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f300cf033cc38f0efc38333
noncomputable def c1747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1747trl c1747trr
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1747t⟩
theorem c1747tll_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tll.values = true := by
  decide +kernel
theorem c1747tlr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tlr.values = true := by
  decide +kernel
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1747tll c1747tlr (by decide +kernel) c1747tll_closed c1747tlr_closed
theorem c1747trl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747trl.values = true := by
  decide +kernel
theorem c1747trr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747trr.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1747trl c1747trr (by decide +kernel) c1747trl_closed c1747trr_closed
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 717829397
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303000f1ccfc330f0cf3c33ff0cccc03c30cf0c33030000c03030030c33f30
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc3c0e000cccc330fc0803020cc08c3cd30334cccd33f34300e
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 717829437
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf303cf3c0ff0ffc0f30fcc0c3000c3030f0c0cf0
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7ffc03c70f133f3cfcf0f0f3cfcf0ffc
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bfcd0c0b3020f373cdc334ccdf334fcd
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f33c3bf0ef03830ecc3b033
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 717829457
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f331003c433313ccf3f33c3ccc4fc3cff0f00c3c000c330300f0f0333c
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc033fc308300efc038f302fcc0bc0cdfc3c4c0cd0cc08f0c2
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 717829477
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc33020c03800f1000c33030030f0c0cd
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 717829557
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0ff000f303cf0c0f3000c303030c0cf0
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f13cf0cfc3ff30f1
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3c0bf023038302f3343cdcf37302
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf033cc38f0efc3b333
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 717989217
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3034c0cd003c73ff0000c4000dcf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33333cccc0330c0383c0e330cc3c020cc08000230f34cfcd0c0083f02
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 2) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 718149217
noncomputable def c1754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c1754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c0cd333373ff00cfc333f00ffc000f1
noncomputable def c1754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1754tll c1754tlr
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cccc33303ccccc330f038c03300ccc300e03c083f02030080fcd33f3400020cc080c0e
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1754t⟩
theorem c1754tll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tll.values = true := by
  decide +kernel
theorem c1754tlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlr.values = true := by
  decide +kernel
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1754tll c1754tlr (by decide +kernel) c1754tll_closed c1754tlr_closed
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 3278309217
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f00c3c30c20c038c033003c4c0cd000c3303000cc43302
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 4558309217
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c0f0cc08300e300ccc0cd033343330000c33030003c40302
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 5838309217
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd0333433f00ffc000f10fcc030f0000c330300ccc03cf0
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c0c3300ccc0f3303c08300e03f3403020cc08c033
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 8398309217
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf330303cc033330ccc3330fc08300e30f34cfcd0cc083c0e
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 9678309217
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd333340031ccfc33ff0003c73f30cc3c33c30000c33030cccc33cf0
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303cc333300cccc3333ccc3f020c0383c0233f3430020cc083c0e
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 2) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 10958309217
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033400f10033733f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303cc33333ccc0c33000ccc033330cc300e0cc083f0200008cccd30f34cfcd00c083c0e
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 12238309217
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033400f10033733f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f30ccccf33030cc0033300cccc330c03833020fc08cfcd33334c3cd00c083c0e
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 14798309217
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c3f0cc08300e300ccc0cd033343330000c33030003c40302
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 16078309217
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf302fcc0bc0cdfc3c4c0cd0cc0bf331003c43331000c330303ccc4f0f1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f3f0fffc3f0ccffc033030fff00efc308300e300cc3c3f
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61634) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61634) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 17358309217
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc300e300ccc0cd000c33030003c43302
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 21198309217
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33f30003c030f00ccc33330000c33030cf0c03f30
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd303340ccd3333400f1cf3c333f0cffc003f1
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1765tll c1765tlr
noncomputable def c1765trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0c0383c0e0c3380f0233f3403020cc083f02
noncomputable def c1765trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030fccc3f30cfccf33030cccc3330cccc03f
noncomputable def c1765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1765trl c1765trr
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765trl_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trl.values = true := by
  decide +kernel
theorem c1765trr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765trr.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1765trl c1765trr (by decide +kernel) c1765trl_closed c1765trr_closed
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 2) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 22478309217
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf33030fcc033330ccc3330fc08300e30f34cfcd0cc083c0e
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 23758309217
noncomputable def c1767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03f30cfcc03330000c33030cf0c33330
noncomputable def c1767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033373ff00f3c33cf0ccfc000f1
noncomputable def c1767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c1767tll c1767tlr
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fcc33333ccccc33300cc0c3300ccc300e0fc0800c20cc08c3cd33f34030203c083c0e
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1767t⟩
theorem c1767tll_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tll.values = true := by
  decide +kernel
theorem c1767tlr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tlr.values = true := by
  decide +kernel
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c1767tll c1767tlr (by decide +kernel) c1767tll_closed c1767tlr_closed
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 718629237
noncomputable def c1768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033ff0003300c33c3cf000c303030c0ff0
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c73ccc330ccc0f30fcc
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1768tll c1768tlr
noncomputable def c1768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3323ccbf323f37fcdc3343cdcf34332
noncomputable def c1768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcff0e0c3b30e3c3b033
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tll.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tlr.values = true := by
  decide +kernel
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trl.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trr.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 718629257
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdc3c700dc0c4ccc3f300f1ffc3cf03fc3c3000c0c3033c0c0c
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3cc38c0e0c3b033ccc8c320ccb3cd33343cd3f34f32
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 718629337
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc033cf03fc3ff0f0c0f3000c303030c0cf0
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13330fcc0c3330c3c300f1
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f323038332ccc8f32cf34fcd3337ccd0f37fcd
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc3b0330c3b30e3c3b333
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 718629457
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0c40f1c3c40cd
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3ccbf3230383323f37fcdf0cb332
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033cc38f0efc380f3
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 718629477
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3433320cf34c0cdf033733cd003c430fccc3f0f0f0000c33030fc3c300f1
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fccc3f3f00cf3f0e300cc03f3f3c3b0f0e33c38f00e3ccc8300e03c383f0e
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 718789217
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e3cc8332cccbf320334cf1f3c40f100c0c30c3c70cd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 718949217
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0e33c8f32fccbcf20cc80cdc3340f100c0c30c3c7332
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 719109237
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c0c00c303030c00f1
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f03b03333cff320ccb3323cc8c0e
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 719109257
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c833233340cdc337ccd03c7c0cc0c7c3000c0c3030330f1
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0cfc33c3cf30e3c38c0e3ccbf320c3bf0e
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 719109277
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc8ccd03370cdf337c0c03c7c3000c0c3030330f1
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0ccc33c3cf30e3c38c0e3ccbf320c3bf0e
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 719109297
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc8c0ec3370f10337c0c00c0c3003c4332
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 719109337
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33c40f1c3c7cf1303000cc030c3000c3030f0c3c0c
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0ccf0efc380f30c38c0ef038f320ccb332fccb30e
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 719109457
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c833233340cdc337ccd03c7c3cf0c7c3000c0c3030f30f1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0cfc33c3cf30e3c38c0e3ccbf320c3bf0e
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 719109477
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320cc8ccd03370cdf337c3c03c7c3000c0c3030f30f1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc0f3c0cfc33c3cf30e3c38c0e3ccbf320c3bf0e
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 719109497
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8ccd03370cdf337c3c03c7c3000c0c3030f30f1
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0cc0f3c3ccf0efc3830efcc8c0ecc3b033
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 719429357
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cc3ff20c0383cf20ccc830f20cfc800f100cc40f3100f300030cc0c00ccc03f30c0cd
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 719429437
noncomputable def c1784tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c0c0f3303c3c0f3f030000c330303c0c0f0f0
noncomputable def c1784tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cdc03c4c0cd0c334ccfc0c3f00cfcc33f000f1
noncomputable def c1784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1784tll c1784tlr
noncomputable def c1784trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e00c3b030e30c3b33320cf3733cd0ccc8300e
noncomputable def c1784trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3c03ccc0f300fccc03303c3b0f0e33c3800f3
noncomputable def c1784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1784trl c1784trr
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1784t⟩
theorem c1784tll_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tll.values = true := by
  decide +kernel
theorem c1784tlr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tlr.values = true := by
  decide +kernel
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1784tll c1784tlr (by decide +kernel) c1784tll_closed c1784tlr_closed
theorem c1784trl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trl.values = true := by
  decide +kernel
theorem c1784trr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784trr.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1784trl c1784trr (by decide +kernel) c1784trl_closed c1784trr_closed
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 719429477
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf03373cfcf33f03cfc003c730fc033f3303c000c330300c3f0ccfc
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f33cc38c033f00ccf00e0cc38f3320cccb33320c03b330e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 719589257
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03334c0f1033c4ccf1ccc30c031000c33030cc03000f1
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc330eccc38c033cccc8300ecc0c803320cccb300e
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 719589297
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf130337330c000c33030cc03000f1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc300e00cc83332cccc8330e
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 719589337
noncomputable def c1788tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0003300cf0c0f3000c303030c0cf0
noncomputable def c1788tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c4fcccc30f0c33300f1
noncomputable def c1788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1788tll c1788tlr
noncomputable def c1788trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038f32fcc8c0ecf343323337ccd0f37332
noncomputable def c1788trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf033cc38f0efc3b333
noncomputable def c1788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1788trl c1788trr
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788tll_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tll.values = true := by
  decide +kernel
theorem c1788tlr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tlr.values = true := by
  decide +kernel
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1788tll c1788tlr (by decide +kernel) c1788tll_closed c1788tlr_closed
theorem c1788trl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788trl.values = true := by
  decide +kernel
theorem c1788trr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788trr.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1788trl c1788trr (by decide +kernel) c1788trl_closed c1788trr_closed
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 719589357
noncomputable def c1789tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc03430d33c7cf1003730d
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1789tll c1789tlr
noncomputable def c1789trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b3323ccbf3230cbc32cf34032c0c8332
noncomputable def c1789trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc3b0330c3b30e3c3b333
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1789t⟩
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tll.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tlr.values = true := by
  decide +kernel
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789trl.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789trr.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 719589377
noncomputable def c1790tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1790tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdc3c4cf1f3c70cd
noncomputable def c1790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1790tll c1790tlr
noncomputable def c1790trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e303bc0e0c3800eccc8f32fccb00e
noncomputable def c1790trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc333fc38033c0cf333
noncomputable def c1790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1790trl c1790trr
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1790t⟩
theorem c1790tll_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tll.values = true := by
  decide +kernel
theorem c1790tlr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tlr.values = true := by
  decide +kernel
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1790tll c1790tlr (by decide +kernel) c1790tll_closed c1790tlr_closed
theorem c1790trl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790trl.values = true := by
  decide +kernel
theorem c1790trr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790trr.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1790trl c1790trr (by decide +kernel) c1790trl_closed c1790trr_closed
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 719589437
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13ff3ffcfcf0cfcf3f00f1
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f323038332ccc8f32cf34fcd3337ccd0f37fcd
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3fc3b0330c3b30e3c3b333
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 719589457
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c700f13c3c70cf13c0c4333ccccf0303c000c33030cc0f000f1
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf334fccdf33370ccd333343ccdfc337c0cd3c337fcf1cf3c4fcf1303340ccd
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c38c30efc03bf3320c038030eccccbc3320cccb0332fc0c8033230cc8f332
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003ccc033f00ccf30e0cc3b330efcc3b00f3
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 2) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 719589477
noncomputable def c1793tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3333c0c3f3303c000c330300c0f0333c
noncomputable def c1793tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c1793tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1793tlll c1793tllr
noncomputable def c1793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccb33cd3c0cbfccdcf334fccd0cf37cccdc3334cccdcc334c0cdf033430cd033343ccd
noncomputable def c1793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1793tll c1793tlr
noncomputable def c1793trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cbf3323c3cb333230ccbc3320ccc8f332
noncomputable def c1793trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38330eccc38c30e3c038030ec0c3bc30e
noncomputable def c1793trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1793trll c1793trlr
noncomputable def c1793trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcfccf300fcf0cf3f03cc0cf3333cf00f3f00cc00f3f3c380f0ec3c38cf0e300ccc0f3
noncomputable def c1793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1793trl c1793trr
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1793t⟩
theorem c1793tlll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlll.values = true := by
  decide +kernel
theorem c1793tllr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tllr.values = true := by
  decide +kernel
theorem c1793tll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1793tlll c1793tllr (by decide +kernel) c1793tlll_closed c1793tllr_closed
theorem c1793tlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tlr.values = true := by
  decide +kernel
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1793tll c1793tlr (by decide +kernel) c1793tll_closed c1793tlr_closed
theorem c1793trll_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trll.values = true := by
  decide +kernel
theorem c1793trlr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trlr.values = true := by
  decide +kernel
theorem c1793trl_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1793trll c1793trlr (by decide +kernel) c1793trll_closed c1793trlr_closed
theorem c1793trr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793trr.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1793trl c1793trr (by decide +kernel) c1793trl_closed c1793trr_closed
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 719589497
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1c03c7f33c003c40cf10ccf3303cfc0f3f030000c330300c0f3333c
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdfc337c0cd3c337fcf1cf3c4fcf1303340ccd
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30e0cc3b330e30c38030ec0c3bc30efcccb33323cccbc332c0cc8c3320ccc8300e
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3f33ccfcf3c33cff0f3033ccccf3f03cf00f3303cff033300ccf033003ccf0f3
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 719589537
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffcccff0cffccf3f330fc333f0c3fccfcf3303ccccf033f0000c330300ffc0c0fc
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff3333ccc3f3300cc330e0fc38c0f303cc803320ccc80ccd033c4c0cd03f34300e
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 719589557
noncomputable def c1796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0c3c3cf0cf000c0c303cc0ff0
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337cf103c70f133c40cd
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1796tll c1796tlr
noncomputable def c1796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef038f32cf34332cccbf32
noncomputable def c1796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf3333c3bf0ec0cc0f3
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1796t⟩
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tll.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlr.values = true := by
  decide +kernel
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trl.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trr.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 1999749217
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd0ccc8c0f100fc703f1003c000f1000c30030cc0c300f1
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3cc0333003c030f0333b0cce0c03b300e0c338ccce
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 3279749217
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c0380cce300ccc0cd000c33030003c43332
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 4559749217
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc030f03fc8300e033383332003c800f1000c330303033403f2
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0x3300), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 8399749217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd333373ff0cf3c333f0003c73330cfcc00c30000c33030cf0c330f0
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f330ccc33333ccc3c0e033383f3233f3433320c038c033
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 9679749217
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c300e03338c033003c4c0cd000c33030030c43332
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 10959749217
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd303373ff0003c4cccdcf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f30cccc033330cccf330f0380ff20c03800f20ccc83f3200fc80cce
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 12239749217
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cc033030cc300e00fc80ff2033383332033340332003c40030cc0c03330303340cf2
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 14799749217
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3400f13033403cd0f3c033f0000c330300c3c03ff0
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03338c03300cfc0ff203cc80cf200fc8300e
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 16079749217
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8300ef03343332cccc830f1cc3c400f1000c33030c03c4c0cd
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033f30cfcc033f00cc033ff33383cce0333b0cce3333b3cce
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 17359749217
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff0333803ce300cc33320c3c800f1000c3303030334300e
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 21199749217
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc80cf23033403cd0ccc83cf0003c430f0000c33030033c003f1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfcc03f00cfcc33f033383cce03fc8300e0c338c033
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 23759749217
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cc033f03fc8300e033383332033c800f1000c330303033403f2
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 9679909217
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c300e0cfc83ff2300cc30f230334333203cc40030cc0c00331003c43cf2
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 3277037217
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c303030c3cf0
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f373f133c7cf10fc400d
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f38033c0cfc0eff34c023038cce
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30f3ccff33c03f30f
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 3277197217
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd03370cd0fc40f1c3c400d00c4ff0ffc0cf000c0c30f3c3031
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3333ccc30fc0ccfce00ccc0e3f34c023338333
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 3277357217
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cd0fc400dc3340f1ffc0031f3c003030c0cf03fc30f1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3333ccc30fc0ccfce00ccc0ec008c023338333
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 3277517217
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd00370f10fc40cd00c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3cf33c03f30f0ccc033c0cccce3008c0e3f3b333
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 3277997217
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ff0ffc0cf000c0c30f0c3cf0
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf370cd333700dc3c43f100340cd
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1814tll c1814tlr
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33f00fccccf330c3cc3300cf0333338fcd3008c0e3f38333
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 3278157217
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cd0fc400dc3340f1ffc0031f3c003030c0cf03fc30f1
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3333ccc30fc0ccfce00ccc0e003b00e3338333
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 3278317217
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd00370f10fc40cd00c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03cf33003c30f0ccc033c0cccce3008c0e3f3b333
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 3278637217
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd333400dc3c43f103340313fc3ff033c003030c3c30f3c00f1
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3333ccc30fc0ccfce00ccc0e3f34c323338333
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 3278797217
noncomputable def c1818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0031f0c7cf000c0c3033c0ff0
noncomputable def c1818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cd0fc73f100370cd
noncomputable def c1818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1818tll c1818tlr
noncomputable def c1818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccccce30cbc323038fce
noncomputable def c1818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0fc33f30ffccf00f0c3cf0f
noncomputable def c1818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1818trl c1818trr
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tll_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tll.values = true := by
  decide +kernel
theorem c1818tlr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tlr.values = true := by
  decide +kernel
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1818tll c1818tlr (by decide +kernel) c1818tll_closed c1818tlr_closed
theorem c1818trl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trl.values = true := by
  decide +kernel
theorem c1818trr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818trr.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1818trl c1818trr (by decide +kernel) c1818trl_closed c1818trr_closed
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 3278957217
noncomputable def c1819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc003103c7cf000c0c3033c0ff0
noncomputable def c1819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f370cdcfc400d03343cd
noncomputable def c1819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1819tll c1819tlr
noncomputable def c1819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0330cccfcef0c8c0e3338033
noncomputable def c1819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3ff0fc33f30ffccf00f0c3cf0f
noncomputable def c1819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1819trl c1819trr
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tll_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tll.values = true := by
  decide +kernel
theorem c1819tlr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tlr.values = true := by
  decide +kernel
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1819tll c1819tlr (by decide +kernel) c1819tll_closed c1819tlr_closed
theorem c1819trl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819trl.values = true := by
  decide +kernel
theorem c1819trr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819trr.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1819trl c1819trr (by decide +kernel) c1819trl_closed c1819trr_closed
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 3279117217
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c0c30f0c3cf0
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd0fc73f100370cd
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300cf033f0cccceff34c323038fce
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30f3ccff33c03f30f
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 3279597217
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd00370f10fc40cd00c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3cf33c03f30f0ccc033c0cccce30c8c0e3f3b333
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
