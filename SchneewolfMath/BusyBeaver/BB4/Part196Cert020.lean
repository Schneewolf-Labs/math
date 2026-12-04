import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1747M : Machine 4 := unpackMachine4 4923847397
noncomputable def c1747tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e498760d0fba261d834c3700026070000761d81c002498760d37ba000981c93700026070000761d1800000000060000076091803ee800260728dc000981c
noncomputable def c1747tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe98761b007da61d86c9371d8760d28dc761d834c371d8760d0079761d8343ee9d8760d30dc261d834937098760d28dc261d8340025d8760d37ba761d834
noncomputable def c1747tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3829540182068) c1747tlll c1747tllr
noncomputable def c1747tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dc0001638077760958e00000194e0800024653820001d194e08fba0000382a3700000e08000412328101f7d8761b0000000328100010e8ca070dc0000382
noncomputable def c1747tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e49875b0b7ba261d6c2a3700025b0b0dc00096c200249875b08003c3abdbadee80025b08003800bdba01ddd875638fba43b0ba6000f04af6ea4dc00096c2
noncomputable def c1747tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31983785358) c1747tlrl c1747tlrr
noncomputable def c1747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063377004) c1747tll c1747tlr
noncomputable def c1747trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ee804c2fd8fba43b0bf6c371d875b0807da617dd201f7d85f74b7ba761d6c29371d875b08009761d6c2a3709875b0b0dc261d6c201e5d875b0a8dc761d6c2
noncomputable def c1747trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f698768bc07df61da2f6e1a000309c07d8000a2f01f7d8268bc003c3a371700010ec247c00380037176e0e000120c00043b0483000f048dc5f7468000c27
noncomputable def c1747trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3797690614915) c1747trll c1747trlr
noncomputable def c1747trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e1a04c3b8c126c3b0ee3049a04c3b8cf268130ee3dd1a04c3b8cfbdc3b0ed33ef604c297cfbd8130ed3000f0ec3b2c07d8130ed301f70ec3b4cfbdc3b0a5f
noncomputable def c1747trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3746c3b0c776e1b0ec31ddb868130c77049b0ec31dcf26c3b0c77049a04c31dcf268130c77dd1b0ec3b8db86c3b0ee3000f0ec25bf7468130c77
noncomputable def c1747trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1041197895395) c1747trrl c1747trrr
noncomputable def c1747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70979275) c1747trl c1747trr
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532996929218) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b0ea61d876004c3b0480098747048c0018000), (unpackWindows 15 3 5 0x7dec07de1b8a37126e37ba1f7401e40049b86ee8d3c9a09340038000), c1747t⟩
theorem c1747tlll_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tlll.values = true := by
  decide +kernel
theorem c1747tllr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tllr.values = true := by
  decide +kernel
theorem c1747tll_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3829540182068) c1747tlll c1747tllr (by decide +kernel) c1747tlll_closed c1747tllr_closed
theorem c1747tlrl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tlrl.values = true := by
  decide +kernel
theorem c1747tlrr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tlrr.values = true := by
  decide +kernel
theorem c1747tlr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31983785358) c1747tlrl c1747tlrr (by decide +kernel) c1747tlrl_closed c1747tlrr_closed
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063377004) c1747tll c1747tlr (by decide +kernel) c1747tll_closed c1747tlr_closed
theorem c1747trll_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trll.values = true := by
  decide +kernel
theorem c1747trlr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trlr.values = true := by
  decide +kernel
theorem c1747trl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3797690614915) c1747trll c1747trlr (by decide +kernel) c1747trll_closed c1747trlr_closed
theorem c1747trrl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trrl.values = true := by
  decide +kernel
theorem c1747trrr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trrr.values = true := by
  decide +kernel
theorem c1747trr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1041197895395) c1747trrl c1747trrr (by decide +kernel) c1747trrl_closed c1747trrr_closed
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70979275) c1747trl c1747trr (by decide +kernel) c1747trl_closed c1747trr_closed
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532996929218) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 4923847557
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233cbff1c0cbcf2cfc70f10fc70fc00c00fc03c4ff1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf30cfc0ff33f3fe3ffb0feffcb03e0ffbffe
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 4923847597
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbc0320c3c8f0f23fff3fffc000c3c0fc0fff000f1
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fbfff2300fbc03e03fc83ff20cfc8f3f2fcfc8fff2
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03f30333cfcff3f303ff8cffe00ff8c3fef0ffbcffe
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cf0c33cf0cffc33ff3cf
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 4031055217
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccc3ffcb03ef30c3f2cfcb0f100c00f1c034ff2
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 4031095217
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccf0fcb03eccfb00dcc3433000c0c3003c40cd
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 4031175217
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333f3fe0fcb03ec3f8cc3
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 4287047237
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f0fecff8fc30fc80f10fc43f000c00f00c3303e
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 4287047257
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cc303c40300c303f2
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 4287047277
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203c70f100cb30c3c3300c00c000c0c33f0c
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30cc0fffcb03e0fcb3f23fc8c03
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 4287047297
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f33e030ccc303c43f200c03300c3303e
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 4287047337
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f33e330c3f200c030c03c703e
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 4287047357
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3130c30cf0c0c0c4cc0c000c00f3030030030c
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8cf32003c8cc32003c40cf1300c8c332
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3cf00f3303cfc0c00fe330f8c33e33cfb3003
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f33c30f30f3cc300f0c300f
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 4287047377
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccfccf8c033c0c0320fc830c00c000c03c703e
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 4287047397
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfccf8003330c3f200c030c03c703e
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 4287047457
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff10fc80f100c03300cf0cf1
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333ccc3c3f83fecff83c3
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 4287047477
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc32c3c7f3c03c7032ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3f00ccc3f03fff2c0fb3f2f3c83f23fc8c03
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 4287047497
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cc303c40300cf03f2
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 4287047537
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f0fecff8fc3c0f83f10fc833c00c00f003c733e
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 4287047557
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f33e330c3f200c033c03c703e
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 4287047577
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c8f0f2fc3c830f2303cbc0f2cc3c8c032f0cf000f100cf00030300f3c03c30cf3c032
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3cc3ff30ffc03f300f3c03c330f0c30cc03ecc00ffcf2cf3c8fcf200fcb30c3
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 4287047597
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f33e030ccc303c43f200c03300cf303e
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 4351095217
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f33e330c3f200c00f10c3703e
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 4351175217
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f0fecff8fc3c0f833d0fc80f100c00f00fc733e
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 4607047237
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c43f2cfcb0f13f33fcc03c4cf1
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec0f80fec3fb3fe
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcfccff3ffcfccf
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 4607047337
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e33cfc0c00c000c30300f1
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 4607047377
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf30f80f333cc3f200fbc0c00c0c0c03c703e
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 4607047537
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333f3fe0fcb03ec3f8cf3
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 4607047577
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f80f10fcb03ef3f0ffc00c3c3c33f3ffc
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3333c3cf3ff8cf333f83fecff83f3
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 4607047597
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cf303c4030f0f03f2
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 4927047237
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e33cc3cc00c000c03300f1
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 4927047277
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333ccf30ffb3fe0fcc0fe0fcb03e03c40300fc03cc0fc70fe
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 4927047297
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f803ec0f80fe03c43f100c03f00f303f2
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3f3cff80f333ccff3
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 4927047337
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3c3fb3fe3fcc3f2c0f83cc00c033003c733e
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 4927047357
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40f310fcc73f3130f300fcc000c00ff000f30cfcc
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe300f8cf3e303f80ff2033c803f230fc8cff2
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcf33f3cc3cc3cf330ff8cffe0c3cf3cf3
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3ccf0fc3c30cfcc33f3ccf
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 4927047377
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8cf33fcc3f2c0f80f100c03cc0ccb0fe
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 4927047397
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3fccccf0ccf0fecff8cf3c0f83f10fc83cc00c00f003c733e
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 4927047477
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0fcb03e03f80f100c03f00ff03f1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf30ffb3fe3ff83f3
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 4927047497
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccfc0f8cf303c40300ff03f2
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 4927047537
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3c3fb3fe3fcc3f10fc83fc00c03f003c703e
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 4927047557
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8cf33fcc3f2c0f80f100c03fc0fc70fe
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 4927047577
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe33ccff30fcb03e00c03fc03c70fe
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 4927047597
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcf3fe33ccff3c0f83f10fc83fc00c03f003c70fe
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 4991095217
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3c3fb3fe3fcc3f2c0f80f100c03300f3733e
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 4991175217
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3c3fb3fe3fcc3fd0fc80f100c03f00fc703e
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 5186247217
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2000f00f0fcb3f200c00f1c3c4ff2
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 5250247217
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f003ffc8003c03f3f2c3c83f2c3c403000c40f103c8ff2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 5314247217
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf300fff2000f00fcfcb0320fcb0f100c00f100c8ff2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 5509447237
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf103330cc00c303000300f1
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcf38fce3fcbff20f3bfce
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 5509447277
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3300f100c303003330f1
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcf38fceffc800e0f3bfce
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 5509447297
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3300f100c303003330f1
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccf3f3bfceffc83cecf38003
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 5509447337
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10333000f10c3c4c330000c0c03000cc000cc
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003cc30f0c33f00c300fc803cec000f0cc3
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 5509447377
noncomputable def c1798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cf03030ccc3000cc03033000c3030ccc0c0c
noncomputable def c1798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccbcf100cb0f1c3300f133c7032
noncomputable def c1798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1798tll c1798tlr
noncomputable def c1798trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcef0383cecf3800ec038ff20fcb3f2ffc8c0e
noncomputable def c1798trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff30f00fcc3ff03030c303300fc033c0ccc3
noncomputable def c1798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1798trl c1798trr
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1798t⟩
theorem c1798tll_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tll.values = true := by
  decide +kernel
theorem c1798tlr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tlr.values = true := by
  decide +kernel
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1798tll c1798tlr (by decide +kernel) c1798tll_closed c1798tlr_closed
theorem c1798trl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798trl.values = true := by
  decide +kernel
theorem c1798trr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798trr.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1798trl c1798trr (by decide +kernel) c1798trl_closed c1798trr_closed
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 5509447397
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303c0303c000f0c03c0c0c03f2003c430f1330c00030300c00c300033003ce
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 5509447477
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3f00f100c303003f30f1
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcf38fceffc8c0e0f3bfce
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 5509447537
noncomputable def c1801tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e16cbeb218a65b2fac882996cbeb221d83eafac801e0fabeb219d83eafac800008cbeb218a63eafac88760005b2a00003eafac88298005b2a0000000018001e000232a18a60016ca86760005b2a20a63eafac8
noncomputable def c1801tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55f5281ec240b65fb0000000328153240b65fb3b0965f57ec00240465fb0f0902d97ec532597d5fb3b0955f57ec002597d5fb14c955f57ec87616cbeb2000955f57ec3c2557d5fb0f0965f57ec
noncomputable def c1801tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1776064592584) c1801tlll c1801tllr
noncomputable def c1801tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14cee5f5dc1ec3b57d7704003e5f5dc1533b57d7707b0502d9db1000f57d7704f0ed5f5dc153140b676c4f0565f5db1ec1597d76c7b0555f5db1531557d76c4f0555f5db1531597d76c4f0502d9db1
noncomputable def c1801tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18a65b3beaa6760faefaaa1d83ebbeaa8298faefaa8000233b91e6298faefaa80783ebbeaa0000fa94e0bb0e82d9dc100000194e094ce82d9dc1ec3b97d77040038119dc13c3a0b677040003ebb91e
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1034791378369) c1801tlrl c1801tlrr
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106910337) c1801tll c1801tlr
noncomputable def c1801trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78000050f87616cee5d8f05000040301e16cee5d98a65b3b97682996cee5d99d85b3b9766760faee5da0a63ebb97601e0faee5da1d85b3beaa01e16cefaa99d85b3beaa6298faee5da1d83ebb976
noncomputable def c1801trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b0502d963f53140b658fcf0502d963f3c1404658ffb0565f563f531404658ffb05011963f531597d58fcf0555f563fec1557d58fd4c50000b23000f57d605c003e5f5817531557d58fcf0565f563f
noncomputable def c1801trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538455) c1801trll c1801trlr
noncomputable def c1801trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14c50000b5b67616cbd55e1d85b2f55782996cbd55e1d8232f55762996cbd55c0785b2f55701e08cbd55d8a6232f55782988cbd55d9d83eaf5578298fabd55c0783eaf5578760fabd55d9d8232f557
noncomputable def c1801trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b0e82d986f533a0b661bcf0e82d986f3c3b97d61bfb0ed5f586f533b97d61bfb0ee5f586f533b57d61bd9d800165678760005959d8a600165676298002159e0a600085678298005959cf0ed5f586f
noncomputable def c1801trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055791307611) c1801trrl c1801trrr
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693893457239) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243679207082) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6408c8016cbeb57d6d97a32f7d5e00200018000), (unpackWindows 13 3 5 0x761d3c3aa6761d833b001e105318a6760a3c14a6280038000), c1801t⟩
theorem c1801tlll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlll.values = true := by
  decide +kernel
theorem c1801tllr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tllr.values = true := by
  decide +kernel
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1776064592584) c1801tlll c1801tllr (by decide +kernel) c1801tlll_closed c1801tllr_closed
theorem c1801tlrl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlrl.values = true := by
  decide +kernel
theorem c1801tlrr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlrr.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1034791378369) c1801tlrl c1801tlrr (by decide +kernel) c1801tlrl_closed c1801tlrr_closed
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106910337) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trll.values = true := by
  decide +kernel
theorem c1801trlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trlr.values = true := by
  decide +kernel
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538455) c1801trll c1801trlr (by decide +kernel) c1801trll_closed c1801trlr_closed
theorem c1801trrl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trrl.values = true := by
  decide +kernel
theorem c1801trrr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trrr.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055791307611) c1801trrl c1801trrr (by decide +kernel) c1801trrl_closed c1801trrr_closed
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693893457239) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243679207082) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 5509447557
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbff10fcb3f1f3c43f13fc70f1cff00f1c3f0030c0c00fc0ff0cf1
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f000c00f3f3bff20f3b3ceff380cf
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 5509447577
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2c3f00f100c303003f30f1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cfceffc83cecf3bfce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 5509447597
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1033f000f10c3c4cf30000c0c03003cc000fc
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33c03c300fc803cec000f03c3
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 5512671217
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2f3340f2c337cf10334ccdc3c403103c4c3000c3030f0c0cf1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccfc00ffce000f00fcf3b00e0f3bff2cfc8ff20038fce
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 5512695217
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c3c40cf10f3c4c330000c0c03000cc000f1
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003cc30f0c33f00c300fc803cec000f0cc3
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 5512719217
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303c0303c000f0c03c0c0c03f20c3c400cd330c00030300c00c30003c403ce
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 5512751217
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2f3f4cf2c3f7cf103f4cfdc3c703103c4c3000c3030f0c0cf1
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc00ffce000f00fcf3bc0e0f3bff2cfc8ff23038fce
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 5512759217
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcb0fdf3c40fd33f40f1c3c4c3000c3030f0c0cf1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cfceff383ce3fcbff2cf38003
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 5512775217
noncomputable def c1810tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x875d6cb6b200775b2dac8775d6cb6b220a836adac8875cdab6b21ca836adac800008cb6b2007736adac882a0005b2a000036adac8875c005b2a0000000018001dc00232a1dd70016ca872a0005b2a1dd736adac8
noncomputable def c1810tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3aee82d9db9000e04676e4eee82d9db9ebbb96d76e4003e5b5db93bbb96d76e550ee5b5db9ebbb56d76e4003d5b5db93bbb56d76e400055b528182a16cb6b200000003281000196d4a0550ed5b5db9
noncomputable def c1810tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969338112712) c1810tlll c1810tllr
noncomputable def c1810tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee965b56ed542556d5bb400965b56ed3ba556d5bb550502d9dc1002556d5bb7ae955b56ed3b940b67707ae565b5dc1541596d770550555b5dc13b9556d7707ae555b5dc13b9596d7707ae502d9dc1
noncomputable def c1810tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x775b3beaa72a0daefaaa0a836bbeaa775cdaefaa8000233b91e01dcdaefaaa1d736bbeaa0000da94e0950902d96ed00000194e08ee902d96ed542596d5bb400901196edeba40b65bb400036bb91e
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4048381761261) c1810tlrl c1810tlrr
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1447004315065) c1810tll c1810tlr
noncomputable def c1810trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77000050f82a16cee5d8ee50000403875d6cee5d80775b3b976775d6cee5d9ca85b3b97672a0daee5d9dd736bb976875cdaee5da0a85b3beaa875d6cefaa9ca85b3beaa01dcdaee5da0a836bb976
noncomputable def c1810trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x150502d98373b940b660dfae502d9837eb9404660dd50565b58373b9404660dd50501198373b9596d60dfae555b5837541556d60dd5050000b23000f56d5c5c003e5b57173b9556d60dfae565b5837
noncomputable def c1810trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c1810trll c1810trlr
noncomputable def c1810trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ae50000b5b72a16cb555e0a85b2d557775d6cb555e0a8232d55701dd6cb555e1d75b2d557875c8cb555c077232d557775c8cb555dca836ad557775cdab555e1d736ad55782a0dab555dca8232d557
noncomputable def c1810trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x150e82d976f3bba0b65dbfaee82d976febbb96d5dbd50ed5b576f3bbb96d5dbd50ee5b576f3bbb56d5dbdca8001656782a0005959ddd7001656772a0002159e0a80008567875c005959faeed5b576f
noncomputable def c1810trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444451191643) c1810trrl c1810trrr
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32001152343) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2050674114218) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6408c8016cb6b56d6d96a32d6d5a00200018000), (unpackWindows 13 3 5 0x2a1debba77760a83950875ceeb80772a0aeb9477280038000), c1810t⟩
theorem c1810tlll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlll.values = true := by
  decide +kernel
theorem c1810tllr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tllr.values = true := by
  decide +kernel
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969338112712) c1810tlll c1810tllr (by decide +kernel) c1810tlll_closed c1810tllr_closed
theorem c1810tlrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrl.values = true := by
  decide +kernel
theorem c1810tlrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrr.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4048381761261) c1810tlrl c1810tlrr (by decide +kernel) c1810tlrl_closed c1810tlrr_closed
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1447004315065) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trll.values = true := by
  decide +kernel
theorem c1810trlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trlr.values = true := by
  decide +kernel
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c1810trll c1810trlr (by decide +kernel) c1810trll_closed c1810trlr_closed
theorem c1810trrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrl.values = true := by
  decide +kernel
theorem c1810trrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrr.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444451191643) c1810trrl c1810trrr (by decide +kernel) c1810trrl_closed c1810trrr_closed
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32001152343) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2050674114218) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 5512799217
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33c03c300fc803cec000f03c3
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 5515847237
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c400c00c3030c030cf1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 5515847277
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c400c00c3030c030cf1
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 5515847297
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c400c00c3030c030cf1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 5515847337
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003c30cfc000c00ce00f38300300fc830f1000c8000c000c0c030003c4000e
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 5515847377
noncomputable def c1816tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c0c03c700c00c30300030c0c
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8c32f3c4032c0cbc32
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1816tll c1816tlr
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333cc03ff38003f00f3cec3383cef03800ec038c0e0338fce
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1816t⟩
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tll.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlr.values = true := by
  decide +kernel
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 5515847397
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0c00cc00f0000c00ce00f3b000300fc830f1000c8000c000c0c030003c4000e
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 5515847457
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fc803233c7cf10fc8c3103c403c00c3030c0f30f1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 5515847477
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f0c83f200c8cf1f3c4c3203c4c3cf0f003c00c3030c0f30f1
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00c003300f00f3f383cecf380ceffc800ec33bfce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 5515847497
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c403c00c3030c0f0cf1
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 5515847537
noncomputable def c1821tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f0c0f0f03c0003cf00c000f0000c30030300c300f0
noncomputable def c1821tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f13c3c7f0f100fc430f1c03c4c0f1f03c730f1
noncomputable def c1821tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1821tlll c1821tllr
noncomputable def c1821tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2000c803f2c0fc8f3f1f0fc433f1ccfc7f3f1
noncomputable def c1821tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbf3f20cfcb33f23cfc80ff2
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1821tlrl c1821tlrr
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1821tll c1821tlr
noncomputable def c1821trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f38c0cef033803cec003800ce3ffcbfff20003b00ce
noncomputable def c1821trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfce03f3b0fce33f38f3cef0f3833ceccf3bf3ce
noncomputable def c1821trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1821trll c1821trlr
noncomputable def c1821trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f0c00f000f3003c0003cff38ffcefff3b0003
noncomputable def c1821trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3cf0cff033c30cfcc33ff0cf
noncomputable def c1821trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1821trrl c1821trrr
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1821t⟩
theorem c1821tlll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlll.values = true := by
  decide +kernel
theorem c1821tllr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tllr.values = true := by
  decide +kernel
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1821tlll c1821tllr (by decide +kernel) c1821tlll_closed c1821tllr_closed
theorem c1821tlrl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlrl.values = true := by
  decide +kernel
theorem c1821tlrr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlrr.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1821tlrl c1821tlrr (by decide +kernel) c1821tlrl_closed c1821tlrr_closed
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trll.values = true := by
  decide +kernel
theorem c1821trlr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trlr.values = true := by
  decide +kernel
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1821trll c1821trlr (by decide +kernel) c1821trll_closed c1821trlr_closed
theorem c1821trrl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trrl.values = true := by
  decide +kernel
theorem c1821trrr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trrr.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1821trrl c1821trrr (by decide +kernel) c1821trrl_closed c1821trrr_closed
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 5515847557
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c40320fc80f1c3c403c00c3030c0f0cf1
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000cc03c03f3ce3f3b0ce00380ce0f3bfce
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 5519047217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c4cf100c303003c7cf1
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf000c00fcf38fceff3b00f
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 5525447217
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33ccf0f0c33f03c300f3b00033003c3cf10c3c40cf133cc00030300c00f30003c403f2
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 5528671217
noncomputable def c1825tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ccc0f30fcc3c3000c303030c0330
noncomputable def c1825tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733130c7c310cc4f31
noncomputable def c1825tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1825tlll c1825tllr
noncomputable def c1825tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334f0df3c430dcc37f0d
noncomputable def c1825tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c1825tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1825tlrl c1825tlrr
noncomputable def c1825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1825tll c1825tlr
noncomputable def c1825trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38ccef3380cec03830ecc3b0ce
noncomputable def c1825trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030f0033f3bfce000c303
noncomputable def c1825trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1825trll c1825trlr
noncomputable def c1825trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fcf0c00fc03fc0f
noncomputable def c1825trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1825trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c1825trrl c1825trrr
noncomputable def c1825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1825trl c1825trr
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tlll_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlll.values = true := by
  decide +kernel
theorem c1825tllr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tllr.values = true := by
  decide +kernel
theorem c1825tll_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1825tlll c1825tllr (by decide +kernel) c1825tlll_closed c1825tllr_closed
theorem c1825tlrl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlrl.values = true := by
  decide +kernel
theorem c1825tlrr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlrr.values = true := by
  decide +kernel
theorem c1825tlr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1825tlrl c1825tlrr (by decide +kernel) c1825tlrl_closed c1825tlrr_closed
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1825tll c1825tlr (by decide +kernel) c1825tll_closed c1825tlr_closed
theorem c1825trll_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trll.values = true := by
  decide +kernel
theorem c1825trlr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trlr.values = true := by
  decide +kernel
theorem c1825trl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1825trll c1825trlr (by decide +kernel) c1825trll_closed c1825trlr_closed
theorem c1825trrl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trrl.values = true := by
  decide +kernel
theorem c1825trrr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trrr.values = true := by
  decide +kernel
theorem c1825trr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c1825trrl c1825trrr (by decide +kernel) c1825trrl_closed c1825trrr_closed
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1825trl c1825trr (by decide +kernel) c1825trl_closed c1825trr_closed
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
