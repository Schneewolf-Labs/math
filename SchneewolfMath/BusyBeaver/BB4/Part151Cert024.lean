import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2462M : Machine 4 := unpackMachine4 23051596677
noncomputable def c2462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31fff3f3cf3f0c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032ff34032f337f0d3334fcdf037ff13037cf1c3c4cf13fc4f0d
noncomputable def c2462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2462tll c2462tlr
noncomputable def c2462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ef03830e003b3f2ffcb00ef3cb0f233cbf320ccb33203c83f2
noncomputable def c2462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33fff383cecf38cce033b0cef33803f
noncomputable def c2462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2462trl c2462trr
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tll_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tll.values = true := by
  decide +kernel
theorem c2462tlr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tlr.values = true := by
  decide +kernel
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2462tll c2462tlr (by decide +kernel) c2462tll_closed c2462tlr_closed
theorem c2462trl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trl.values = true := by
  decide +kernel
theorem c2462trr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trr.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2462trl c2462trr (by decide +kernel) c2462trl_closed c2462trr_closed
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 23054796677
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x98d94a5d01520000e08003b294a45000f4a52914059806ca5d2a4e0000a040000003281000000006012728000180000a0001230a938003615
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca5233c055006cbc7001c3652f1c0028d948cf0000ca5e6e8054806c89f0000ca45c580028d91526000a365e6a8000529489f
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86578050) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x294a32941b2801b00018000), (unpackWindows 4 3 5 0x152549c0028000), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86578050) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 23061196677
noncomputable def c2464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c2464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d03c7cf1fff3c31fcc7ff1
noncomputable def c2464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2464tll c2464tlr
noncomputable def c2464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f038cf2f3c8ff2f0cbf32f334fcdff340f2
noncomputable def c2464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3fff3803f0338ccef338c3f
noncomputable def c2464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2464trl c2464trr
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464tll_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tll.values = true := by
  decide +kernel
theorem c2464tlr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tlr.values = true := by
  decide +kernel
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2464tll c2464tlr (by decide +kernel) c2464tll_closed c2464tlr_closed
theorem c2464trl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trl.values = true := by
  decide +kernel
theorem c2464trr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464trr.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2464trl c2464trr (by decide +kernel) c2464trl_closed c2464trr_closed
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 23067596677
noncomputable def c2465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc34ccd3037c0d3c37cf13fc40f13cc7f3133c7ff1
noncomputable def c2465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2465tll c2465tlr
noncomputable def c2465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef3cbff20038332fcc80323f37fcdf0c80f2
noncomputable def c2465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffcceff380ce3c3bf0e333803f
noncomputable def c2465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2465trl c2465trr
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465tll_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tll.values = true := by
  decide +kernel
theorem c2465tlr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tlr.values = true := by
  decide +kernel
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2465tll c2465tlr (by decide +kernel) c2465tll_closed c2465tlr_closed
theorem c2465trl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trl.values = true := by
  decide +kernel
theorem c2465trr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465trr.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2465trl c2465trr (by decide +kernel) c2465trl_closed c2465trr_closed
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 23070796677
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf294a514003b22a93d000f154a514003aa529452a4e0000a040000003281000000006012728000180000a0001230a938003615
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a5289f015201b227c000455289f0000a94a27c0028d915260001153ce080002a5138200012944e08000322a797
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a4a94a2a90d9100d8c8a80018000), (unpackWindows 4 3 5 0x152549c0028000), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 23077196677
noncomputable def c2467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37cf1f0c7f3103c7ff1
noncomputable def c2467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2467tll c2467tlr
noncomputable def c2467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbcf2ffcbc3ef0cbf32f334fcdff340f2
noncomputable def c2467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33fbcfefff8c3f
noncomputable def c2467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2467trl c2467trr
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tll_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tll.values = true := by
  decide +kernel
theorem c2467tlr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tlr.values = true := by
  decide +kernel
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2467tll c2467tlr (by decide +kernel) c2467tll_closed c2467tlr_closed
theorem c2467trl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trl.values = true := by
  decide +kernel
theorem c2467trr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467trr.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2467trl c2467trr (by decide +kernel) c2467trl_closed c2467trr_closed
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 23080396677
noncomputable def c2468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c37cf1f0c7f3103c7ff1
noncomputable def c2468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2468tll c2468tlr
noncomputable def c2468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbcf2ffcbc3ef0cbf32f334fcdff340f2
noncomputable def c2468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f33fbcfefff8c3f
noncomputable def c2468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2468trl c2468trr
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468tll_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tll.values = true := by
  decide +kernel
theorem c2468tlr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tlr.values = true := by
  decide +kernel
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2468tll c2468tlr (by decide +kernel) c2468tll_closed c2468tlr_closed
theorem c2468trl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trl.values = true := by
  decide +kernel
theorem c2468trr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468trr.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2468trl c2468trr (by decide +kernel) c2468trl_closed c2468trr_closed
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 23083596677
noncomputable def c2469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c2469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2469tll c2469tlr
noncomputable def c2469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c2469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f03f8cfef3f8c3f
noncomputable def c2469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2469trl c2469trr
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tll_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tll.values = true := by
  decide +kernel
theorem c2469tlr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tlr.values = true := by
  decide +kernel
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2469tll c2469tlr (by decide +kernel) c2469tll_closed c2469tlr_closed
theorem c2469trl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trl.values = true := by
  decide +kernel
theorem c2469trr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469trr.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2469trl c2469trr (by decide +kernel) c2469trl_closed c2469trr_closed
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 23086796677
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33f3f3f80cfe0f3fbfcfefc33400f13c334303c000c3f030fc0c4f032
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 23093196677
noncomputable def c2471tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c2471tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cf10fc7ff1f0c7f310ff0ffcfff00f1
noncomputable def c2471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2471tll c2471tlr
noncomputable def c2471trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2f0fbf3203cbcf23f37fcdfc34ccdf337c32
noncomputable def c2471trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ffbffe03f8cfef3f803f
noncomputable def c2471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2471trl c2471trr
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471tll_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tll.values = true := by
  decide +kernel
theorem c2471tlr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tlr.values = true := by
  decide +kernel
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2471tll c2471tlr (by decide +kernel) c2471tll_closed c2471tlr_closed
theorem c2471trl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trl.values = true := by
  decide +kernel
theorem c2471trr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471trr.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2471trl c2471trr (by decide +kernel) c2471trl_closed c2471trr_closed
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 23099596677
noncomputable def c2472tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2472tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccdffc4c0dfcc40f1f3c7c0d
noncomputable def c2472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2472tll c2472tlr
noncomputable def c2472trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff2f0fbf3e03cbcf2ff37c32fcc83f2
noncomputable def c2472trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803ff3f83fe3ff8c3f
noncomputable def c2472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2472trl c2472trr
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472tll_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tll.values = true := by
  decide +kernel
theorem c2472tlr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tlr.values = true := by
  decide +kernel
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2472tll c2472tlr (by decide +kernel) c2472tll_closed c2472tlr_closed
theorem c2472trl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472trl.values = true := by
  decide +kernel
theorem c2472trr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472trr.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2472trl c2472trr (by decide +kernel) c2472trl_closed c2472trr_closed
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 23102796677
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf294a514003b22b93d000f15ca514003ae529452a4e0000a040000003281000000006012728000180000a0001230a938003615
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4a5289f015201b227c000457289f0000b94a27c0028d915a6000115bce080002e5138200012944e08000322b797
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a4b94a2b90d9100d8c8ac0018000), (unpackWindows 4 3 5 0x152549c0028000), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 2) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 24705996677
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aeae9b6d1400000032810001140ca04ab38003715000a0001630002b62858c0000000060167280001800000d8a0600ab38000281
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55cdb69d7015601ba67c0028dd36af000adb4dabc0003a6d89701560000e08055cdb1aa2000136c500c0005a6d897
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737352801093) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26db36d31ba736c40375a6d74dad8a00018000), (unpackWindows 4 3 5 0x156559c0028000), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 2) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737352801093) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 25089996677
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x136b5ad54004ba6db45001336dad54004b6d6b552ace0000a040000003281000000006016728000180000a0001630ab38003715
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28dd36af000136daa9c00036d6aa700016b5aa9c0003a6d897000136c520c00036d548300016b5520c055806e99f
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb5acdb5a6db0dd300dce9b40018000), (unpackWindows 4 3 5 0x156559c0028000), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 25473996677
noncomputable def c2476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33430cd3c337f031000c3f0300c0f000f1
noncomputable def c2476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0cf300fcc03f20cf343fcd3c0c80ff2
noncomputable def c2476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2476tll c2476tlr
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffffcff0f3fcfcff03cfc333f3ccfff33f033fc03ff
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 831) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2476t⟩
theorem c2476tll_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tll.values = true := by
  decide +kernel
theorem c2476tlr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tlr.values = true := by
  decide +kernel
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2476tll c2476tlr (by decide +kernel) c2476tll_closed c2476tlr_closed
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 831) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 10270836677
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a4e0000a0407ca94abc801f3452af2007cca8abc801f2a952ec007c800abc8000000006012728000180000a000123007c814abc8
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ca977e5000e055df94003a9577e5000f455df94003a952cd12a4e000de54003ca8ccc1000e054b344003d152cd1
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2477tll c2477tlr
noncomputable def c2477trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1277800050f000ea52a4f8003d14a93e000f2a2a4f8a93800a93e00014640e080002a54382000aa951898003814a93e
noncomputable def c2477trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77aa5455f01dea52957c077d14a55f01df2a2957c077800a55f0152054a87c0002952a1f0001454a87c077814a55f
noncomputable def c2477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78170135) c2477trl c2477trr
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9528a9295202a52a32545514a529405280050000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477trl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trl.values = true := by
  decide +kernel
theorem c2477trr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477trr.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78170135) c2477trl c2477trr (by decide +kernel) c2477trl_closed c2477trr_closed
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 10293236677
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0ff0c8cfdf3f4c3ef0c4cfcf3f0c3c00c3c3003f00f1
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 10299636677
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x627538200013ab62580548000382000f5c4ef54003e313bd5000156c4e0800000032812a4e000de54002800048c0000000060127280001802a4e0000a04003ceadbc5
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ef5c6313c07be318c4f49de000143c07baa75c3701ef3ae313c003ceb89de000f5c62778002aa756a600015c4ea780006313a9e2a4e002a6f8003e3189de
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22684187294) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x318c57189d70a9d7189d71302a73ab40050000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22684187294) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 12034036677
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000c032f0c800f33f7c3103c4c3c00c3c3030c7cfd
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 20510836677
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c4c3c00c3c3003c00fc
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0e33f7cfdf0cbc0e
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 20539636677
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffcf0c40f133f3cfc00c3c3030f0ffc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfef0c83f2f0f83fe
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 20542836677
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7c313ff3ffc03c4cfcf3f03f000c3c3030f03fc
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcffefff8cfef0cbc3ef3fbc3f
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 23067636677
noncomputable def c2484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a4e0000a0407cad6bbc801f345aef2007cca8bbc801f2b952ec007c800bbc8000000006012728000180000a000123007c816bbc8
noncomputable def c2484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ca977e5000e05ddf94003ad777e5000f45ddf94003ad72cd12a4e000de54003ca8ccc1000e05cb344003d172cd1
noncomputable def c2484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2484tll c2484tlr
noncomputable def c2484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3816b93e000145ca878002ae546262a4e002e4f80548172a1e00014640e080002e5438200012a320580002d72a1e
noncomputable def c2484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77ae545df01deb5ad77c077d16b5df01df2a2d77c077800b5df000f45ae4f8003ca8b93e49de000163c077816b5df
noncomputable def c2484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987150654) c2484trl c2484trr
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb9528b92d7202e52a32545d16b5ad605ac0058000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2484t⟩
theorem c2484tll_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tll.values = true := by
  decide +kernel
theorem c2484tlr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tlr.values = true := by
  decide +kernel
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2484tll c2484tlr (by decide +kernel) c2484tll_closed c2484tlr_closed
theorem c2484trl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484trl.values = true := by
  decide +kernel
theorem c2484trr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484trr.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987150654) c2484trl c2484trr (by decide +kernel) c2484trl_closed c2484trr_closed
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 23093236677
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 23096436677
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fe3ff8cfef0cbc3ef3fbffe
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 23099636677
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd3ff7c3100c3c3030f00f1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 23102836677
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e75382000ab9d5a980548000382000f5bcf354003def3cd5000156c4e0800000032812a4e000de54002800048c0000000060127280001802a4e0000a04003ceadcc5
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f35bdef3c07cdef7bcf00017bcea7c07cae75bb701f33adef3c0004ead897015205cea7c003def79e6000f3ade798003d6f79e649de000163c00056f3a9f
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726789044670) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bd6f79d6eb9d6f79d6f302e73ab40058000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726789044670) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 24450036677
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f7c3100c3c3030f00f1
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0f0cc3ff0fccff
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 24706036677
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffd3c0cbf0fd033c4f0fdfcff43f3cfc0c40f30000c3f0300c0f000f1
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffff03f3ffc80fc33c3fcf3ff
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 25090036677
noncomputable def c2491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffd33f7cfdf0c4030f0c0c3c03c7c32
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  decide +kernel
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 25474036677
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3100c3c3030f00f1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 1294852677
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef33bcfdc3c4cfdf0cbc313ff3ffc0ff0030f0c0c3ccff00f1
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 2574852677
noncomputable def c2494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c400f1fcff333fc3cff300310c0f303f0f0fc3f030000c0303000fc033fc
noncomputable def c2494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cef003cf0323c3f7f0fd3c33bfff1003f7cff103fc70ff13ffc700fd
noncomputable def c2494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2494tl c2494tr
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2494t⟩
theorem c2494tl_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tl.values = true := by
  decide +kernel
theorem c2494tr_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494tr.values = true := by
  decide +kernel
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 2) c2494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2494tl c2494tr (by decide +kernel) c2494tl_closed c2494tr_closed
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 3854852677
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc30c43fc00c3c3030f33fc
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338032c3c4cfdf3f7c32
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 7694852677
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fcfc0c403fc0cff0f3fcfc0c003f0000c030303c0c0303c
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003c30ce3c33bf0ce3c3f7f0fd03fc400fd0c3f4f032
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 8974852677
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bccef3f40f133f7c3230c4ffcfff0c3c00c3c300ff3c31
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 10254852677
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce30c8cfdf3f7c32f0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 15374852677
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4ffcfff03fc00c3c3030f33fc
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef33bcfd03c70f133f7c32
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 16654852677
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff03fc00c3c3030f33fc
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338c32c3c4cfdf3f7c32
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 20494852677
noncomputable def c2501tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3f3f003fc03ff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c3f7fffcfc0c400f103ff03ffc0cff0f3fcfcff0fffc
noncomputable def c2501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2501tll c2501tlr
noncomputable def c2501trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0cf3bfffd3c0c8f0ce03ff43ffd0cff4f3fdfcff4fffd
noncomputable def c2501trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc0ff30fffc3fffff3bc03ffcf383fce3ff38c0ff
noncomputable def c2501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2501trl c2501trr
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2501t⟩
theorem c2501tll_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tll.values = true := by
  decide +kernel
theorem c2501tlr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tlr.values = true := by
  decide +kernel
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2501tll c2501tlr (by decide +kernel) c2501tll_closed c2501tlr_closed
theorem c2501trl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501trl.values = true := by
  decide +kernel
theorem c2501trr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501trr.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2501trl c2501trr (by decide +kernel) c2501trl_closed c2501trr_closed
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 21774852677
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff3c3c00c3c3030f03fc
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef33bcfd33c7cf133f7c32
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 10270852677
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3def2cb12a4e000de54003b2f2cb12a4e0000a0407cb2f7bc801f37bdef20000000328101f23932ea000032efa9c00017bbea70002800048c000000006012728000180015201bea7007cc997bc8
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5ef2657015201c995c00032f2657002b7bde4f800ac99793e002acbde4f8000498a817000a39314980005e4c3820000c540e08003def77e5000f265df94003b2f77e501520000e08a9a800393e
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016638657) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bb2f7932f7bc997900721c9926280018000), (unpackWindows 5 3 5 0xa92a4e001c0028000), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016638657) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 23070852677
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf294aed4003c9aabc5000ed54aed400000032812a4e000de54003aa52bb50001295ea700003557a9c0000a95ea70002800048c000000006012728000180015201bea70a938000281
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa949b5c0004a526d7015201c9b5c00aca5295e000126aa25c00035526d7002ad54a578a9a800393e002b26aa57800035513820000a934e080004a4d382000a393549800aaa5295e
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a4a949aa900721c9b26a80018000), (unpackWindows 4 3 5 0x152549c0028000), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 1326852677
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0c3c00c3030f0c3c3c
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fbcfd33c7cf133f7c32
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 2606852677
noncomputable def c2506tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff0f3fc3ffc3fff00c0f3f0f03cfc3f030000c330303c3c3f3f0
noncomputable def c2506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f400f1f00f7c0fdffff3c03103ff03ffc3fff3f031
noncomputable def c2506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2506tll c2506tlr
noncomputable def c2506trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cffbfffd3c0c8f0fef3ff43ffd0cff4f3fdfcff4fffd
noncomputable def c2506trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cfffffbf00ffcff83ffe3fff8f0cf
noncomputable def c2506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2506trl c2506trr
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2506t⟩
theorem c2506tll_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tll.values = true := by
  decide +kernel
theorem c2506tlr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tlr.values = true := by
  decide +kernel
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2506tll c2506tlr (by decide +kernel) c2506tll_closed c2506tlr_closed
theorem c2506trl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trl.values = true := by
  decide +kernel
theorem c2506trr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506trr.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2506trl c2506trr (by decide +kernel) c2506trl_closed c2506trr_closed
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 3886852677
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313ff3ffc30c43fc00c3c3030f33fc
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef3fb032c3c4cfdf3f7c32
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 7726852677
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfef3f40f133f7c32fff03fc3ff0c3c00c3c30f0f3c31
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 14126852677
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 15406852677
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 16686852677
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 21806852677
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 23086852677
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0c8cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 23102852677
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf39ceed4003cdabbc5000ed5ceed400000032812a4e000de54003ae73bb5000139dea700003577a9c0000b9dea70002800048c000000006012728000180015201bea70a938000281
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb9cdb5c0004e736d7015201cdb5c00ace739de000136ae25c00035736d7002ad5ce778a9a80039be002b36ae77800035713820000b9b4e080004e6d382000a39b569800aae739de
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ce6b9cdab980731cdb36ac0018000), (unpackWindows 4 3 5 0x152549c0028000), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 2) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 3854860677
noncomputable def c2515tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54806fb9d928e000de540003eed795000176bca064a380002810000000ca04a938003795a4b201be370002beed8bc8cb201be3714728000180000000006012728000180000a0001230a938000281
noncomputable def c2515tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9524000143cb19006fa5f8ca8000e4f80588df79369662000e4fb319000050f8c940000e0a5490df7ca901520000e08b190df7ca9a49401bee740028df76a5cc6437df2a69250000382
noncomputable def c2515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415114255261) c2515tl c2515tr
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf700defbb40018000), (unpackWindows 15 3 5 0x1496632cc654952598c8b194b310163492a32500a9928e549c0028000), c2515t⟩
theorem c2515tl_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tl.values = true := by
  decide +kernel
theorem c2515tr_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515tr.values = true := by
  decide +kernel
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 2) c2515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415114255261) c2515tl c2515tr (by decide +kernel) c2515tl_closed c2515tr_closed
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 7694860677
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfbb5e5400065af2812a4e000de540000003281016237d3320a938000281000176bca04058d14acc8000b4cb62f0058a94acc8000afbb62f0000000018049ca0000600002800048c000aacb62f0058be8acc8
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c6437d159cb19514a5672c64fa2959cb19006fa5f016345664d8058be999362c64a52959c0588df7936000afa65b140548000382000aa565b14000532d795015201bee740028df76a5000b4565b14058a959936
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45275029) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f4cd15952b237dc6fa006fa65aacb5f76be8aa294a5280018000), (unpackWindows 5 3 5 0xb10152549c0028000), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45275029) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 8974860677
noncomputable def c2517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc7ff31003c7f331fc0c4f3313fcc43ffc0c0f033fcfcfc00030fc0c3f0f0fffc0f031
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fc0cff0f3cffce3c338f3cef003ffffd0fff4fffdfcff7f0fd0cff4f3fd03ff4f032
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2517t⟩
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tl.values = true := by
  decide +kernel
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 2) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 15374860677
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfcb5e54a9380037958d16000de5400000032812a4e0000a063458000281000196bca04b1d80738f42c7601be3d371d806f8f4000a0001230000000018049ca00006028b28000180000afcb62f371d80738f4
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c6801bef9e3b88003a4edc68000163c0588df9a36dc6801cfb7405480003828ee2000e8fa3b88e7ddd18ee237f77440588e7ddd18d2e000e6f40028df96a52c6801bfab771a006fead016237f7744b1a0073edd
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683253917) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fc807300defcb40018000), (unpackWindows 11 3 5 0x1b8ecb1dee342c691dc4058c68b0152549c0028000), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683253917) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 20494860677
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003c40ff10fff0303c0cff3f0313ffc0f3f0fcfc0f0f0000c3f030fc3c3fff0
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff03ffc3ff3ff38f0ce3cf3bc03fffff43ffd3fff7f3fd0cff4f3fd03ff4f032
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 2) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 21774860677
noncomputable def c2520tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c72d7b7750002b5ed8bc000afbb62f0002800048c000000006012728000180d9ca00006033bc8000dac
noncomputable def c2520tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf6bca073b380002810000000ca073bc806fdd42c72fbb77533bcbeeddd42c7201bf750a938000281
noncomputable def c2520tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555349945812) c2520tlll c2520tllr
noncomputable def c2520tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa37dda9639d806fb9dde7601bee740003eed7952a4e000de573b380037950000d7b5e54054806fb9d
noncomputable def c2520tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e7776d732779dbdb5cc9016376d7324058bdb5cc9000b76bdb1639d800bcc9de76002f32639dbdb5cc9
noncomputable def c2520tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735770309) c2520tlrl c2520tlrr
noncomputable def c2520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98235009) c2520tll c2520tlr
noncomputable def c2520trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8e76fbb5f9779db5ed7e50162fbb5f94058b5ed7e5016237d732639d8df5cc9de7637d732639db5ed7e5
noncomputable def c2520trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde760000e0b3bc8df76ed01520000e0b3bcddaf6ed2c72f6bdbb73bcbdaf6ed2c7376bdbb4b1c8df76ed
noncomputable def c2520trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821915789285) c2520trll c2520trlr
noncomputable def c2520trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde7637de4d80588df79368e7637de4da39dddaf9368e76f6be4db79dbdaf936016376be4db79dddaf936
noncomputable def c2520trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcee401beb7f3b93eedabf2c6401beb7f3b935edabfde76000e4fb3b9000058f2c64d7b6afcb193eedabf
noncomputable def c2520trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447460284734) c2520trrl c2520trrr
noncomputable def c2520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23821220150) c2520trl c2520trr
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821948067017) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bef76bded7806f7ddad7b40018000), (unpackWindows 10 3 5 0x379dc73bcef258e405880a9cece549c0028000), c2520t⟩
theorem c2520tlll_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tlll.values = true := by
  decide +kernel
theorem c2520tllr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tllr.values = true := by
  decide +kernel
theorem c2520tll_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555349945812) c2520tlll c2520tllr (by decide +kernel) c2520tlll_closed c2520tllr_closed
theorem c2520tlrl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tlrl.values = true := by
  decide +kernel
theorem c2520tlrr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tlrr.values = true := by
  decide +kernel
theorem c2520tlr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735770309) c2520tlrl c2520tlrr (by decide +kernel) c2520tlrl_closed c2520tlrr_closed
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98235009) c2520tll c2520tlr (by decide +kernel) c2520tll_closed c2520tlr_closed
theorem c2520trll_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trll.values = true := by
  decide +kernel
theorem c2520trlr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trlr.values = true := by
  decide +kernel
theorem c2520trl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821915789285) c2520trll c2520trlr (by decide +kernel) c2520trll_closed c2520trlr_closed
theorem c2520trrl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trrl.values = true := by
  decide +kernel
theorem c2520trrr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trrr.values = true := by
  decide +kernel
theorem c2520trr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447460284734) c2520trrl c2520trrr (by decide +kernel) c2520trrl_closed c2520trrr_closed
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23821220150) c2520trl c2520trr (by decide +kernel) c2520trl_closed c2520trr_closed
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821948067017) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 23054860677
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff7f3fd03ff433fd3c3f7f0fd3cff40ff1fc0c400f10cff00030fc0c0303c0fff3f03d
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff03ffc3ff3ff38f0ce3cf3bc03f3ffc8f3f2fcfc8f0f2ffff4f032fc3cbfff2
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 2) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 3886860677
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x54806fb9d9a8e000de540003eed795000176bca066a380002810000000ca04a938003795a4f201be370002beed8bc8cf201be3714728000180000000006012728000180000a0001230a938000281
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9d26000143cb19806fa5f8ce8000e6f80588df79b69e62000e6fb319800050f8cd40000e0a7498df7ca901520000e08b198df7ca9a4d401bee740028df76a5cc6637df2a69350000382
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2419409222557) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdf700defbb40018000), (unpackWindows 15 3 5 0x149e633cc6749d2798ccb19cf31016349aa33500a99a8e549c0028000), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 2) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2419409222557) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 7726860677
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c3ccf3f33c3fcf0f03c000c3f0300c0f3f03c
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff4f0fdfc3f40ff10fff3f031003c7f03d
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c8f032fc0c8fffdfcff40ffd0fff7fffd
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3ff0cffcf3cfffefffc8f0fe3cffbf00f
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 2) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 9006860677
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4aeb695015201b6a74a938003695000155b4a040005d6d2810000daada54002caeb7b42a4e0000a04002800048c000000006012728000180000adaaded00000003281
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf8b65295f2be3294a57caf8806d957015ed95e2b8057ca578ae2be236ca57c057ca52bc501520000e080578db2bc5000ad95d6f4002ca575bd015ed94af140578db58ae
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685462949) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1295db2b8db594a4d9486d9006d95d6daac0018000), (unpackWindows 5 3 5 0xaf0152549c0028000), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685462949) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 15406860677
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd03fc7f03dfc3f43ffcfc0c4303c000c3f0300cff000f1
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3fffbf03ffc3fcf0323c3f8fffd03ff43ffdffff4f3fe
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 16686860677
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x196bca04a9380037959ace0000a040000003281000176bca04002beed8bc000bbcb62f16728000180000000006012728000180000a0001230a938000281
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58ef3bccd8cebbcef334002e7796c58ceafbef336b3abefbccdacd601bee740028df76a50000fbb5e540006f2d795015201bee767598df7dad
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659524294549) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacea000e6fa33a8df79ee01637de66d8058e7799b68cea000e6f80548000382acd60000e08b19e779dd52c677de7756759df79dd59d679de77540588df79b6
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb19ef3bae79d67bceeb9e759806fadf2c66fbeeb9e759befbae7aceb9de67ba759800058f8ceb7de67bab3adf799ee8ceb9de67b8b19806fadf
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970655619566) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970757610701) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379dbefbcef37de46fb806fde5afbb40018000), (unpackWindows 11 3 5 0x159d633aceb32c6602c6b3580a99ace549c0028000), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659524294549) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970655619566) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970757610701) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 21806860677
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd03fc4f0fdfc3f43ffcfc0c4303c000c3f0300cff000f1
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3fffbf03ffc3fcf0323c3f8fffd03ff43ffdffff4f3fe
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 23086860677
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff40ffd0cff4f0fdfc3f4f3fd003c43ffcfc0c4303c000c3f0300cff00ff1
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff03f3fffbfffefc3fff0fe3cff8f0323fff7fffd3c3fbf3fe
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 1294868677
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4c3c00c3c3000f3c31
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce30cbc320f38fce
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
