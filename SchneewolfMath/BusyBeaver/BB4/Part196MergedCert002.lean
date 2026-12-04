import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1826M : Machine 4 := unpackMachine4 5528695217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2033340cf2033c400f10c3c43cf10fcc0333033cc00330000c0c03030cc00f31
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf33c3cc30f0cc3c3f0f30f0cccc3c0f0cc0c3c000f00c3c330cc00f
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 5528719217
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0333033cc0cc30000c0c030030c0c330
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000c03f200f380ccd003c430f10f3c40cf2
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0f0cc33330f00c300c0f0303c3c0cc0c3
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c330f3003ccc0f30c3ccf0f
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 5528759217
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003c3f0fc000c03f200f38c3c3033f400f10c3c43f30000c0c03003cc40cf2
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 5528775217
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001988ca058a76776ca8000f2dd32c0003e774cb067592ddb2a18a74b76ca800000000600000533118001d800232a19d66776ca8
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6e5b91e00008cee478000006538200011194e080006e45382000e04676c4eceeed9db100019dc8a040006e9989d000f9dcb6c4ec56ed9db9
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79110785) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x766e5ba4b01d88cee92c003cb72617000f9dc985cec56e9974701d94cc543c003800361701d96cee5d8ec5000040301d8000143c003e623617
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19d667765673b3bbb659bd8a74b74567629d9dd159d9d64b76567eb15b96ed6fac5233bb5b5395b96ed4d4e5233bb5353956ceed4fac55b3bb5b
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31771048523) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31771049642) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5b3b4677b96f76cee9902339dda5bb677496e99dca5b953310011988c0018000), (unpackWindows 7 3 5 0x76758a733ac01d876280038000), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79110785) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31771048523) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31771049642) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 5528799217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1033f400f10c3c40cf133cc03f30000c0c03003cc00f31
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f33c3c3f0f00f0f03c300fc803cec000cc3c3
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 5531847237
noncomputable def c1831tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c1831tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f0c03c730c3033c0c0c30f0c
noncomputable def c1831tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1831tlll c1831tllr
noncomputable def c1831tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ff1f3c43f1cfc7ff1
noncomputable def c1831tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbf320ccb3323cc83f2
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1831tlrl c1831tlrr
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1831tll c1831tlr
noncomputable def c1831trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0efc3830ec038c0ef03b30e
noncomputable def c1831trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc033f3bfce000fc03
noncomputable def c1831trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1831trll c1831trlr
noncomputable def c1831trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cfc3330fcc30f0ffc3
noncomputable def c1831trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1831trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1831trrl c1831trrr
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tlll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlll.values = true := by
  decide +kernel
theorem c1831tllr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllr.values = true := by
  decide +kernel
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1831tlll c1831tllr (by decide +kernel) c1831tlll_closed c1831tllr_closed
theorem c1831tlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrl.values = true := by
  decide +kernel
theorem c1831tlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrr.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1831tlrl c1831tlrr (by decide +kernel) c1831tlrl_closed c1831tlrr_closed
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trll.values = true := by
  decide +kernel
theorem c1831trlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlr.values = true := by
  decide +kernel
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1831trll c1831trlr (by decide +kernel) c1831trll_closed c1831trlr_closed
theorem c1831trrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrl.values = true := by
  decide +kernel
theorem c1831trrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrr.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1831trrl c1831trrr (by decide +kernel) c1831trrl_closed c1831trrr_closed
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 5531847277
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c30cf00f3b00030cf0c30f103cc80f0c000c0c030003c403f2
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 5531847297
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc830f1033c43cf133cc00f0c000c0c03003cc000f1
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03c300f3b000300f0c33c3
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 5531847337
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc800f10c3c4cc30000c0c030030c00f0c
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f3303f0f0300f3b0003c300c33c3
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 5531847377
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f0ccc30f0c03c7c0cc030c0cccc0030c0c0330003030c
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ec038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3fc0c0c30c0cc03f00cf03ff3b3ce3f3bf0ecc38f0e0f38003
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3ffc30f0cfc3003c0cf
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 5531847397
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc830f103cc80f0c000c0c030330c000f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f3303f0f03c000c0c03c300c33c3
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 5531847457
noncomputable def c1837tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0f0c3cf0f333000c30300cc003c
noncomputable def c1837tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c313cf3f3c30c4f31
noncomputable def c1837tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1837tlll c1837tllr
noncomputable def c1837tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032f3c4ff1ffc7032
noncomputable def c1837tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038ff2fcc83f2cfcbff2
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1837tlrl c1837tlrr
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1837tll c1837tlr
noncomputable def c1837trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef33bf0e0c3b30e3c380ce
noncomputable def c1837trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc033f3bfce000fc03
noncomputable def c1837trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1837trll c1837trlr
noncomputable def c1837trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cfc3330fcc30f0ffc3
noncomputable def c1837trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1837trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1837trrl c1837trrr
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1837t⟩
theorem c1837tlll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlll.values = true := by
  decide +kernel
theorem c1837tllr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tllr.values = true := by
  decide +kernel
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1837tlll c1837tllr (by decide +kernel) c1837tlll_closed c1837tllr_closed
theorem c1837tlrl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlrl.values = true := by
  decide +kernel
theorem c1837tlrr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlrr.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1837tlrl c1837tlrr (by decide +kernel) c1837tlrl_closed c1837tlrr_closed
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trll.values = true := by
  decide +kernel
theorem c1837trlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trlr.values = true := by
  decide +kernel
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1837trll c1837trlr (by decide +kernel) c1837trll_closed c1837trlr_closed
theorem c1837trrl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trrl.values = true := by
  decide +kernel
theorem c1837trrr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trrr.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1837trrl c1837trrr (by decide +kernel) c1837trrl_closed c1837trrr_closed
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 5531847477
noncomputable def c1838tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c000f0303c3c0f0cc30000c0c030f00c3cc30
noncomputable def c1838tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ff3cffcf00f3c0f0f0fc3cff0f03f3c
noncomputable def c1838tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c1838tlll c1838tllr
noncomputable def c1838tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc32fc0c80c320f0c830323c3c7f0f1000c8f032
noncomputable def c1838tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc833f23cfcbff3203cc83f323fcc803f2
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1838tlrl c1838tlrr
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1838tll c1838tlr
noncomputable def c1838trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e3f03bfc0e03c380c0e0c038f00efc0383c0e
noncomputable def c1838trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00f00030c00cf3ceffc3803ce0cf3bf3ce
noncomputable def c1838trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c1838trll c1838trlr
noncomputable def c1838trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c30fc0cff03ffc0ffc03c300c3c033f00f0f03
noncomputable def c1838trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33ccc0ffcf0cc00ff003fcc0f
noncomputable def c1838trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1838trrl c1838trrr
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 6 3 2 0xfcf0fc300), c1838t⟩
theorem c1838tlll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlll.values = true := by
  decide +kernel
theorem c1838tllr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tllr.values = true := by
  decide +kernel
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c1838tlll c1838tllr (by decide +kernel) c1838tlll_closed c1838tllr_closed
theorem c1838tlrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrl.values = true := by
  decide +kernel
theorem c1838tlrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrr.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1838tlrl c1838tlrr (by decide +kernel) c1838tlrl_closed c1838tlrr_closed
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trll.values = true := by
  decide +kernel
theorem c1838trlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trlr.values = true := by
  decide +kernel
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c1838trll c1838trlr (by decide +kernel) c1838trll_closed c1838trlr_closed
theorem c1838trrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrl.values = true := by
  decide +kernel
theorem c1838trrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrr.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1838trrl c1838trrr (by decide +kernel) c1838trrl_closed c1838trrr_closed
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 5531847497
noncomputable def c1839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f3cccf0f3c03c7c3cc0f0c3cccc0030c0c033000f033c
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ec038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3fc0c0c30c0cc03f00cf03ff3b3ce3f3bf0ecc38f0e0f38003
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3ffc30f0cfc3003c0cf
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 5531847537
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee56776cb00000000ca04fd76e56ca83f5d9ddb2a0ee56e56cb00001b952270000677489c000000006000004a911800001ba446000770008ca8
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x677291e00008cee47800044653820001b948e08000677238201fb2b676e407eeed9db901dd2b676a40776ed9da9000e04676e40000065382
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86127233) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e772a4b000e8cee92c003d2237173b95b95191cee5677464701dd2a4543c0776e9150f000f6cee5d8ee5000040301dc000143c0038003717
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fbbb65dbcfd76e565673f5d9dd959c07ecad976feb959dcad6fae5233bb5b72999dcad4dca6233bb5372996ceed4fae55b3bb5b
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1035188811) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1035189946) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb6768cef76ccad902339ddb72b6774dca99dcb748ca910011488c0018000), (unpackWindows 6 3 5 0x7e9fae01dc77280038000), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86127233) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1035188811) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1035189946) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 5531847557
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320c3c40cf10f3c40f3c000c0c03033cc000f1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33c33c300f3b0003c0f0cc00f
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 5531847597
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc803f20c3c40cf10f3c4cf3003cf00330000c0c03030cc000f1
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f30c3ccf0fc330f03c3c000f00c30330c33c3
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 5535047217
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003ccc0f03c0f0003c300f0f0300fc800f10c3c40c30000c0c030330c003ce
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 5541447237
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf13333ccc00c3030c0300f1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcff8ffe3fcbff20ffbffe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 5541447297
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 5541447337
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303f0c0300ffb0003c0c0c30f10c33000f1330c00030300c00c3000c3003f2
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 5541447397
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf100fc800f10c3c40cf130cc030cc000c0c03000cc03ccc
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c030f30c3c30cf0330f0cc3c000c00c3c030cc00f
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 5541447537
noncomputable def c1848tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15cbeb314c60016ca85760005b2a0000232facc531997d72a007865f5ca80000000060000065f518001e000232a15d865f5ca8
noncomputable def c1848tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a9beb97ec00260465fb0009beb97ec62a6fae5fb0f055b2facc3c155cbeb33b05572facc63156cbeb33b055b2facc
noncomputable def c1848tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702240647884) c1848tlll c1848tllr
noncomputable def c1848tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62bafae77060a602d9db1000e0467704003beb9dc16298fae76c60a63eb9db182a60b65fb000000032810000fa8ca058a602d9db1
noncomputable def c1848tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b05573beb200015cee6798c5573beb23c155cefac8000546538262ba0b677060ae82d9dc100000194e08000233b99e
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245931015617) c1848tlrl c1848tlrr
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694770239468) c1848tll c1848tlr
noncomputable def c1848trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0000143cf055b3b9f6ec156cee7d8f0500004033c155cee7dbb05573b9f63c156cefacbb055b3beb263155cee7d98c55b3b9f6
noncomputable def c1848trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a602d963f6298fae58fe0a63eb963f62980b658fd8a6011963f000e000e05c003bea381763140002c8e0a6011963f
noncomputable def c1848trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32319165711) c1848trll c1848trlr
noncomputable def c1848trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c50000b5b63156cbd95cf055b2f657ec156cbd95cf05572f6573c148cbd95fb05232f65763155cbd95fb05572f657
noncomputable def c1848trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ae82d986f62bafae61be0aebeb986f62ba0b661bd4c600165675318002159d4c665f5567576197d559d5d80016567
noncomputable def c1848trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055791307611) c1848trrl c1848trrr
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702186120791) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702244892338) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b2fae408c8016cbeb6cbeb97a32f0010fa8c0018000), (unpackWindows 12 3 5 0x82bac5755d800f0531905318a6760a3c14c6280038000), c1848t⟩
theorem c1848tlll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlll.values = true := by
  decide +kernel
theorem c1848tllr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tllr.values = true := by
  decide +kernel
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702240647884) c1848tlll c1848tllr (by decide +kernel) c1848tlll_closed c1848tllr_closed
theorem c1848tlrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrl.values = true := by
  decide +kernel
theorem c1848tlrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrr.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245931015617) c1848tlrl c1848tlrr (by decide +kernel) c1848tlrl_closed c1848tlrr_closed
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694770239468) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trll.values = true := by
  decide +kernel
theorem c1848trlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trlr.values = true := by
  decide +kernel
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32319165711) c1848trll c1848trlr (by decide +kernel) c1848trll_closed c1848trlr_closed
theorem c1848trrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrl.values = true := by
  decide +kernel
theorem c1848trrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrr.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055791307611) c1848trrl c1848trrr (by decide +kernel) c1848trrl_closed c1848trrr_closed
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702186120791) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702244892338) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 5541447577
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 5541447597
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff20ffb3f2f3c43f23fc80f1c3c4cfc00c3030f3f0cf1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0033ffbffe003f0cf
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 5544711217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f3343f2cfc8cf1f3c40f100c3030c3c4ccd
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe000f00f0ffb3feccf8f3efcf8ffe
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 5544719217
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd00fc80cf10f3c430cd30cc000f1000c0c03000cc030f1
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c030f30c3c30cf0330f0cc3c000c00c3c030cc00f
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 5544759217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcb0fdf3c40fd33f40f1c3c4c3000c3030f0c0cf1
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cffefff83fe3fcbff2cff8003
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 5544799217
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff20ffb3f2f3f43f23fc8cf1f3c40f100c3030c3c4cfd
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0033ffbffe003f0cf
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 5547847237
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c0c00c3030f030cf1
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 5547847277
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f0c83f200c8cf1f3c703203c4c0cf03000c00c3030c0330f1
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00c003300f00f3ff83fecff8cfeffcbc3ef3fbffe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 5547847337
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c7f00c003c4300c000c0c03000030f00c
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff0033003c03fe00fc8f03e0c3fb0003
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 5547847377
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8c32f0cb3f233c40f1c3c4c0c00c3030f033cf1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00fffe000f00fcffbcfe0ffbc3ec0f8c3e33f8ffe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 5547847457
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbc3233c7cf10fcbc3103c4c3c00c3030f0f30f1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 5547847477
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c3c00c3030f0f0cf1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 5547847497
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c3c00c3030f0f0cf1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 5547847537
noncomputable def c1862tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1e348c5596597ce0c3a348000071f3000748c5596597ce0c3974400085592c0000000000000c000000015659643000005d100021564b0000748000021f30
noncomputable def c1862tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x39744b00000855b2348c3885596595c01744b00000855b000000085596595c30e38e00001c7ce000005c02156594448c3970085596510748c3885596595c
noncomputable def c1862tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2561742337849319224) c1862tlll c1862tllr
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1e36597e18d2a348c38071f8633a0000076597e18d2805d12c000001b220000006590c51c08000000021f8571e1d230e01c7e18ce9230e8c001c7e14948c38e00071f84e400001c00087e1491e38d265965f84c400000196590c5010001d265965f84c401e34996597e1318e38d265965f84c4000000000314702
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x38e38e000000708c00001c00000d217000007659643485c000748000000c0f00748c000000200d744b6c0000008030001d2559659303c748c38071f8578e00001700021f4619230e5c001c7d1860005d10000082df878e38d965f8634a8e38e36597e18d28e5d12c000001b7230e5d100001c2dfa348c38071f8578e
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x48c3a300071f4a1c78e38d96597d2878e38e365965f4a1c00078d96597d2878e38d255965931fcc3a348000070c7f0078e365965f4a1c01e349565964c7f8e348c215659399ce8d230000001c7300748c215659399d230e38000854e671d230e008559399e348c38021564e671e348c215659399c78e349565964c7f
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 880703866046385751) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506755671155530) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x71f65965f00021f00001c559659215659008559000215000008659643000003000000), (unpackWindows 25 4 6 0x8e38e31e38e30078e348c3a30001e348c3970000178e38d21e38d230e8d20078d20001d230e5d10005d130e38e48c38e8d230e1d230e8e348c1e348c00748c39744b01744b000007000000), c1862t⟩
theorem c1862tlll_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tlll.values = true := by
  decide +kernel
theorem c1862tllr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tllr.values = true := by
  decide +kernel
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2561742337849319224) c1862tlll c1862tllr (by decide +kernel) c1862tlll_closed c1862tllr_closed
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 880703866046385751) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506755671155530) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 5547847577
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ecfcbc320fc8ff233c40f1c3c4c3c00c3030f0f3cf1
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8003c03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 5547847597
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcbc3ecfcbc320fc8ff233c40f1c3c4c3c00c3030f0f3cf1
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf003f00fc33fffe000f3fef3f83fe3ffbc03
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 5551047217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c43f2cfcb0f100c303003c4cf1
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fffe0ffb3fe3ff8003
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 5557447217
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a177d6ec58acddf5bb1000e0456ec400000032810001778ca04003ddf5bb15418004aaa150656efaa856595bbeaa00760008aa80000000060000056ef18001d95bbeaa15960012aa8
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8314faddf9b2c53eb77e6cb152adf308ec54ab7cc283152adf308ec53eb77e68314fadf3080003eb779e3b14fadf3080003c6538262b20956ec4000006538200008adde7b2c53eb7cc2
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694367046577) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8314fade0ff2c53eb783fcb148ade0fcec522b783f83148ade0fcec53eb783f000f778d85c07656ef50f000e000d85cec5000040383152addf9b2c54ab77e601d8000143e0c50000923
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a0095597d8ac825565f62a177d597d596001255762a0045597d8acddf565f56595bbd55d506000855754195bbd55e0c5000094b83152ade0ff2c54ab783fcb14000252d5060012557
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015032805439) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015032805350) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x956efadd15b8255bbea045400956ef0011778c0018000), (unpackWindows 10 3 5 0x18acb1505658a830076658a831476280038000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694367046577) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015032805439) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015032805350) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 5560647217
noncomputable def c1867tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8320fbbeec400056ef281000efbbeec4ec83eefbb16658004aaa00000003281000000006000760008aa86418004aaa00003eef281
noncomputable def c1867tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb335bbeec72c856efbb13b335bbeec60ccd6efbb1000f5bbeec4ec856efbb13b32fbbeec60ccbeefbb1cb32fbbeec60c856efbb1
noncomputable def c1867tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3489726921649) c1867tlll c1867tllr
noncomputable def c1867tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8adde78000006538200017794e080005df779e3b320956ec60cc8255bb13b200956ec60c80255bb1cb200956ec72cc8255bb1
noncomputable def c1867tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x764ab77e601d977ddf999065df77e6665977ddf999064ab7cc2641977df3099965df7cc201d92adf3099964ab7cc2
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31773916354) c1867tlrl c1867tlrr
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940661681) c1867tll c1867tlr
noncomputable def c1867trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x665977de0fe0c5000092301d977de0fd9065df783f000e000d85c003beef61766592addf98ec5000040301d8000143c003d6ef617
noncomputable def c1867trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6658004955f2c5000094b6418002155d906001255764192ade0fd9964ab783f64188ade0fd99622b783f01d92ade0fe0c5000094b
noncomputable def c1867trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31711787071) c1867trll c1867trlr
noncomputable def c1867trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83335bbd97e0c856ef65fcb215bbd97ceccd6ef65f8332fbbd97f2ccbeef65f8320fbbd97f2c83eef65f3b32fbbd97cec856ef65f
noncomputable def c1867trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32cc825565fcb20095597cecc825565f8332095597cec8025565f3b20045597e0c8011565fcb20045597e0c8025565f
noncomputable def c1867trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490960045663) c1867trrl c1867trrr
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015825757791) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719675877350) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12add15bddf704aa045400956ef7dde00200018000), (unpackWindows 11 3 5 0x196660cc9d99cb210640ec8332c641803b00038000), c1867t⟩
theorem c1867tlll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlll.values = true := by
  decide +kernel
theorem c1867tllr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tllr.values = true := by
  decide +kernel
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3489726921649) c1867tlll c1867tllr (by decide +kernel) c1867tlll_closed c1867tllr_closed
theorem c1867tlrl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlrl.values = true := by
  decide +kernel
theorem c1867tlrr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlrr.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31773916354) c1867tlrl c1867tlrr (by decide +kernel) c1867tlrl_closed c1867tlrr_closed
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940661681) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trll.values = true := by
  decide +kernel
theorem c1867trlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trlr.values = true := by
  decide +kernel
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31711787071) c1867trll c1867trlr (by decide +kernel) c1867trll_closed c1867trlr_closed
theorem c1867trrl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trrl.values = true := by
  decide +kernel
theorem c1867trrr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trrr.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490960045663) c1867trrl c1867trrr (by decide +kernel) c1867trrl_closed c1867trrr_closed
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015825757791) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719675877350) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 5563847217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3fecfc8ff2ffc8cf1f3c40f100c3030c3c43f2
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00ffff8003c03cccf
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 5567047217
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33f0fc3c000f03c303f0cc00f
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 5573447257
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c700c00c000c00c40f1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1871M : Machine 4 := unpackMachine4 5573447457
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c703c00c003c00c40f1
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 5576655217
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb00d03c8cf2c3c7c3103c703100c003130c400d
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 5576695217
noncomputable def c1873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3313c0c4cc313f0c40330000c030300f0c0c031
noncomputable def c1873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20033430f20f3c8cc0d003c40cf130034c30d
noncomputable def c1873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1873tll c1873tlr
noncomputable def c1873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c3c0c0fc303c030f0c030f33b0003f000fcc03
noncomputable def c1873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf30c3cf30f0c33ccc0ff330cc00f3c03cfc0f
noncomputable def c1873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c1873trl c1873trr
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1873t⟩
theorem c1873tll_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tll.values = true := by
  decide +kernel
theorem c1873tlr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tlr.values = true := by
  decide +kernel
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1873tll c1873tlr (by decide +kernel) c1873tll_closed c1873tlr_closed
theorem c1873trl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trl.values = true := by
  decide +kernel
theorem c1873trr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873trr.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c1873trl c1873trr (by decide +kernel) c1873trl_closed c1873trr_closed
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 5576775217
noncomputable def c1874tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x328172a00c36f420a8030dbd0775c0c36f40003830dbd001dc0c36f421d7030dbd072a0dbb6f41dd736edbd0875cdbb6f4000036edbd00000000060000036f318001dcdbb6f420a836edbd0
noncomputable def c1874tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bba00636e7aee8018db9543b86df6e4eeee1b7db9ebbb86df6e407e8018db9543b76df6e4eeeddb7db9ebbb76df6e40770008da9000176dca0400061b799d000f76df6e4003e1b7db9
noncomputable def c1874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98972289) c1874tlll c1874tllr
noncomputable def c1874tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x542976ddbb400a61b76ed3ba976ddbb55050018dc1002976ddbb7aea5db76ed3b940063707ae561b7dc1541586df7055055db7dc13b9576df707ae55db7dc13b9586df707ae50018dc1
noncomputable def c1874tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x875cdbefaa9ca836fbeaa01dcdbefaa800036e53820000dbee879dd736fbeaa00000194e0baea00186ed54280061bb407a00186edeba986ddbb550a61b76ed3ba80061bb40004c65382
noncomputable def c1874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024989034221) c1874tlrl c1874tlrr
noncomputable def c1874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1447001427385) c1874tll c1874tlr
noncomputable def c1874trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21d7031ba7601dc0c6e9d9dd7031ba7682a0dbee9da1d736fba7672a0dbee9d8003831ba7601dcdbee9da0a8031beaa000e046faea1d7031beaa01dc0c6faa9dd7031beaa72a00c6faa9dd736fba76
noncomputable def c1874trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b9586de0dfae561b7837eb9576de0dcfd70000c233b9576de0dd5055db7837000f76ddc5c0038003717000f798dc5c077000050f82a00c6e9d8ee5000040301dcdbcd43c003e1b7717
noncomputable def c1874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969245764214) c1874trll c1874trlr
noncomputable def c1874trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x875c0c3557dca8030d55f01dc0c3557dca836ed55f82a0dbb557ddd7030d55f775cdbb557cee561b784f01dcdbb557d50500188373b9400620dfae500188373b9576de13e1d736ed55f
noncomputable def c1874trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xebba0061dbd50e801876f543b86dddbceeee1b776febbb86dddbceee801876febbb76dddbc07e800876f3bbb76dddbdca80000c63775c000318e1d70000c6382a0000318d50eddb776f
noncomputable def c1874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244123612511) c1874trrl c1874trrr
noncomputable def c1874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444553652279) c1874trl c1874trr
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244178067114) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc61b7bb6edbcc186b6ed0011798c0018000), (unpackWindows 14 3 5 0x150ef5dd3bba03f60a83950875ceeb80772a0aeb9477280038000), c1874t⟩
theorem c1874tlll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlll.values = true := by
  decide +kernel
theorem c1874tllr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tllr.values = true := by
  decide +kernel
theorem c1874tll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98972289) c1874tlll c1874tllr (by decide +kernel) c1874tlll_closed c1874tllr_closed
theorem c1874tlrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrl.values = true := by
  decide +kernel
theorem c1874tlrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlrr.values = true := by
  decide +kernel
theorem c1874tlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024989034221) c1874tlrl c1874tlrr (by decide +kernel) c1874tlrl_closed c1874tlrr_closed
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1447001427385) c1874tll c1874tlr (by decide +kernel) c1874tll_closed c1874tlr_closed
theorem c1874trll_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trll.values = true := by
  decide +kernel
theorem c1874trlr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trlr.values = true := by
  decide +kernel
theorem c1874trl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969245764214) c1874trll c1874trlr (by decide +kernel) c1874trll_closed c1874trlr_closed
theorem c1874trrl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrl.values = true := by
  decide +kernel
theorem c1874trrr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trrr.values = true := by
  decide +kernel
theorem c1874trr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244123612511) c1874trrl c1874trrr (by decide +kernel) c1874trrl_closed c1874trrr_closed
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444553652279) c1874trl c1874trr (by decide +kernel) c1874trl_closed c1874trr_closed
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244178067114) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 5579895217
noncomputable def c1875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1303c400f1c03c7c0f13c0c4c031f00c4c030000c30030f00c3f031
noncomputable def c1875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f20cfcb33f230fc803f2c0fcbc3f23c3c830f2cc3c8003200037000dc00cbf0f2
noncomputable def c1875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1875tll c1875tlr
noncomputable def c1875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ce00f3b03ce3c33830cecc33bf0ce3033800cec0338c00e0003b000ef003bc0ce
noncomputable def c1875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cffc03fc00f3c03c30cf0c00f0003f000cf3ce0cf3b33cefcf38c00f
noncomputable def c1875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c1875trl c1875trr
noncomputable def c1875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1875tl c1875tr
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1875t⟩
theorem c1875tll_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tll.values = true := by
  decide +kernel
theorem c1875tlr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tlr.values = true := by
  decide +kernel
theorem c1875tl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1875tll c1875tlr (by decide +kernel) c1875tll_closed c1875tlr_closed
theorem c1875trl_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trl.values = true := by
  decide +kernel
theorem c1875trr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875trr.values = true := by
  decide +kernel
theorem c1875tr_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c1875trl c1875trr (by decide +kernel) c1875trl_closed c1875trr_closed
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1875tl c1875tr (by decide +kernel) c1875tl_closed c1875tr_closed
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 5579975217
noncomputable def c1876tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031cc0c70031300c7c031303c3c0f0000c000f0c03c00031
noncomputable def c1876tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc7c3f10cfc733f100fc703f1fc0c400f1c03c4c3f1
noncomputable def c1876tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1876tlll c1876tllr
noncomputable def c1876tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f23c3c8c0f2f03c830f2c00c800f2000f7003d000cb00f2
noncomputable def c1876tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc8cff2f3fc83ff2f0fc80ff200fcb03f230fcb0ff2
noncomputable def c1876tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1876tlrl c1876tlrr
noncomputable def c1876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1876tll c1876tlr
noncomputable def c1876trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cecc33b00ce3033bc0ce3003bc00efffc8000ec003800ce
noncomputable def c1876trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3b0fce33f3bcfce30f3bc3cefc33803cec0f380fce
noncomputable def c1876trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1876trll c1876trlr
noncomputable def c1876trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c3003c003cc00fc000cc0033ff3bffce0000fc003
noncomputable def c1876trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cff033c30cf3c03ff00f3033f30cf
noncomputable def c1876trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c1876trrl c1876trrr
noncomputable def c1876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1876trl c1876trr
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1876t⟩
theorem c1876tlll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlll.values = true := by
  decide +kernel
theorem c1876tllr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tllr.values = true := by
  decide +kernel
theorem c1876tll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1876tlll c1876tllr (by decide +kernel) c1876tlll_closed c1876tllr_closed
theorem c1876tlrl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlrl.values = true := by
  decide +kernel
theorem c1876tlrr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlrr.values = true := by
  decide +kernel
theorem c1876tlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1876tlrl c1876tlrr (by decide +kernel) c1876tlrl_closed c1876tlrr_closed
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1876tll c1876tlr (by decide +kernel) c1876tll_closed c1876tlr_closed
theorem c1876trll_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trll.values = true := by
  decide +kernel
theorem c1876trlr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trlr.values = true := by
  decide +kernel
theorem c1876trl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1876trll c1876trlr (by decide +kernel) c1876trll_closed c1876trlr_closed
theorem c1876trrl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trrl.values = true := by
  decide +kernel
theorem c1876trrr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trrr.values = true := by
  decide +kernel
theorem c1876trr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c1876trrl c1876trrr (by decide +kernel) c1876trrl_closed c1876trrr_closed
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1876trl c1876trr (by decide +kernel) c1876trl_closed c1876trr_closed
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 5589447257
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c33b00033003c00f10c3c8c031000c0030c3c0c403f2
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 5589447277
noncomputable def c1878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3313c0c4c3310ccc4c031000c0033000c303031
noncomputable def c1878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33803f2003380cf2033c400f20c3c83cf2
noncomputable def c1878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1878tll c1878tlr
noncomputable def c1878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc33030fc0c3c330fc0030f33b00033000f00c3
noncomputable def c1878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf30f0c33cc30f3003c300f3c03c330f
noncomputable def c1878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1878trl c1878trr
noncomputable def c1878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1878tl c1878tr
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1878t⟩
theorem c1878tll_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tll.values = true := by
  decide +kernel
theorem c1878tlr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tlr.values = true := by
  decide +kernel
theorem c1878tl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1878tll c1878tlr (by decide +kernel) c1878tll_closed c1878tlr_closed
theorem c1878trl_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trl.values = true := by
  decide +kernel
theorem c1878trr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878trr.values = true := by
  decide +kernel
theorem c1878tr_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1878trl c1878trr (by decide +kernel) c1878trl_closed c1878trr_closed
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 2) c1878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1878tl c1878tr (by decide +kernel) c1878tl_closed c1878tr_closed
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 5589447297
noncomputable def c1879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc4033130cc4c031000c0033000c30f031
noncomputable def c1879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333803f20c3380cf2003c40cf10c3c83cf2
noncomputable def c1879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1879tll c1879tlr
noncomputable def c1879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330fc0c30330f00c3c000fc0030030cc0c3
noncomputable def c1879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf30f0c33cc30ff330cc00f3c03c330f
noncomputable def c1879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c1879trl c1879trr
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1879t⟩
theorem c1879tll_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tll.values = true := by
  decide +kernel
theorem c1879tlr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tlr.values = true := by
  decide +kernel
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1879tll c1879tlr (by decide +kernel) c1879tll_closed c1879tlr_closed
theorem c1879trl_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trl.values = true := by
  decide +kernel
theorem c1879trr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879trr.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c1879trl c1879trr (by decide +kernel) c1879trl_closed c1879trr_closed
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 2) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 5589447337
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20c338fc31003c430f2300c4f031000c00c3000c30cc31
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00f3303cfc0fc0c0fc303f000f0c03f300cc00f
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 5589447357
noncomputable def c1881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3130cc40c31330c43c31300c43031000c0033000c30f031
noncomputable def c1881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00ce0c3383cce0c3c83cf2003c40cf1003c803f2
noncomputable def c1881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1881tll c1881tlr
noncomputable def c1881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330fc303c030fc0c3f300f0303f000f0c033300cc303
noncomputable def c1881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc30f3cc3c30cf3303c3c0f3003c300f3c03cfc0f
noncomputable def c1881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1881trl c1881trr
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1881t⟩
theorem c1881tll_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tll.values = true := by
  decide +kernel
theorem c1881tlr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tlr.values = true := by
  decide +kernel
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1881tll c1881tlr (by decide +kernel) c1881tll_closed c1881tlr_closed
theorem c1881trl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trl.values = true := by
  decide +kernel
theorem c1881trr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881trr.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1881trl c1881trr (by decide +kernel) c1881trl_closed c1881trr_closed
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 5589447397
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3130cc4f031330c43c31000c4c031000c0033000c303031
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000c00ce0c3383cce0c3c83cf2003c40cf1003c803f2
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3c330cc303f0c0f00c33300fcc03f000c0c03c300f0303
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc30f3cc3c30cf3303c3c0f3003c300f3c03cfc0f
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 5589447457
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f20f3c80cf1003c430f10f3c4f03133cc4033c000c00f30300c4ff31
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33ccf0f3003cf00f3fc3fc003c0f0c03ce0c3383ccec000fc3c3
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 5589447477
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c33b00033003c00f10c3c8c031000c0033c3c0c403f2
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 5589447557
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc830ce033c430f20f3c8c3313ccc4c031000c0033c3c0c400f1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3c03cc30f3cc3f0cc3f330f00c3c000fc003f030cc00f
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 5589447577
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333803f20c3380cf2033c430f20f3c8f33130cc43331300c4003000cc0033c3c0c400f1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3cc3c30cf30c3cc00f3c03c330f3330fc0c3c330f00c3c000fc0033030fccc3
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 5589447597
noncomputable def c1887tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc4033130cc4c031000c0033000cf0f031
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333803f20c3380cf2003c40cf10c3c83cf2
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1887tll c1887tlr
noncomputable def c1887tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cf30f0c33cc30f3003cf00f0cc3cccc30330f0cc33030f0003f000f00c3f030fccc3
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1887t⟩
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tll.values = true := by
  decide +kernel
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlr.values = true := by
  decide +kernel
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  decide +kernel
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 5592695217
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20c33800f100c3430f23c0c4cc31000c00c30300c4fc31
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf00f3303cfc0fc0c0fc303f000f0c03f300cc00f
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 5592775217
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f6005b2c4ecdcb36cb1000f4cd32c4003db32cb1000f2cd32c4003db34cb100016cca2740004b3228100014cc8a0400000032810000000060000066511800001288ca040760008ca9
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x382d996e01d99b665b80766699daa00019966478000669991e000e04676c8000006538200011194e08ec55334cb93b376cdb2c4ec54b34cb93b156cd32e40006645382
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017323416753) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x766659a4b629d996692cec553327473ed80002c8cec54b327473b156cc9d1c003cb32617000f4cc985c003800361701d8000143c076665150f000f288d85c003db32617
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xecdd3346673b376cd199c07d800866766d80b66d4d9b666d9b533b372cd199d8a766d9a4b66d99966d4d8a702d9a4b629d9a6692c07602d9a4b01d99b6692d9b66699b53
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782967883) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460163) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x19b6416ce699ccb36cda99b4b36002d6cd299a4b34b6654cca59966510011288c0018000), (unpackWindows 6 3 5 0xecd80fb01d876280038000), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017323416753) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782967883) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460163) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 5595895217
noncomputable def c1890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3830ce030c830f200fc8fc31003c4f031000c0c031330c40c0d
noncomputable def c1890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0f0c33cc00f3c03ccc0fc0c0fc303f000f0c03f300c3303
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c1890t⟩
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  decide +kernel
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 5599047217
noncomputable def c1891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331003c4c3313f0c403310ccc40c31330c43031000c0c0313c0c43c31
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000f0c030f33b00033000c00ce0c3383cf20c3c80cf200fc80cce
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1891tll c1891tlr
noncomputable def c1891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc330cccc33030fc0c30330fc3030030f0303f300c030330c0f00c3
noncomputable def c1891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf30c3c330f3cc3c3c0f3f03cf00f3003c300f3303c030f
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1891t⟩
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tll.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tlr.values = true := by
  decide +kernel
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trl.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891trr.values = true := by
  decide +kernel
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 2) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 5605447257
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c7c0c00c0c0c00c40f1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03ccfef3f80fe3fcbff2c3f8003
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 5605447337
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003cf00fc000c03f20c3fbc003003c4c0313c0c4300c000c0000c3c03030f2
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 2) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 5605447457
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c7c3c00c0c3c00c40f1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03ccfef3f80fe3fcbff2c3f8003
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 5605447537
noncomputable def c1895tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x81ace7e63346b39f98c71ec27e63206b09f98cd1ac27e630a5b39f98c55c9f9cde2f827e7368b349f9cda00027e4f1c0000000c0000393c30030a9f9ad60a5b09f98c
noncomputable def c1895tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1cc0084ca47339ad3290000031405e8f9ce7dc1e9e739f70000f0c5015a3e739f71a8c0c27dc7a30309f707a40427dc007427e69001f39f9a45a30309f71a8f9ce7dc
noncomputable def c1895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122326481292) c1895tlll c1895tllr
noncomputable def c1895tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x7ac03097456b39ce5d15ac0309745ab00625d17ac0189745ab00c25d17afe73de056bf9cf7816afe73de05abc0c37811d5e73ddc56bc0c37817af030de056b00625d1
noncomputable def c1895tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x206b096fb2d1ac25bec9c79896fb281a625becb469896fb2296c25bec801d0de956007cf7a55801c84d5327ace739744000314702007ad354c8a59896fb2
noncomputable def c1895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114682553809) c1895tlrl c1895tlrr
noncomputable def c1895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31474333553) c1895tll c1895tlr
noncomputable def c1895trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x30a000200c730000a0fd1acf78ef8a5b3de3be81acf78ef9c7b3de3bed1ac378ef8a5b0de3be81ac378efb46b396fb2296ce5beca06b396fb271ece5bec9c7b0de3be
noncomputable def c1895trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x6af030825debc0c20977af018825d6bc0620976af018825d6bc0c20971d5e6b713ecd00018431d5008713d570001023007003305c01cf0cc1730a9f958fef80003063
noncomputable def c1895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30930094607) c1895trll c1895trlr
noncomputable def c1895trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xbe0000c30ecd00030c37ace73d27d6b39cf49f6ace73d27d5727e5eaf6ac030d27deb004349f5ac030d27d6b004349f6afe73825debf9ce0976ac010d27deb00c349f
noncomputable def c1895trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x346b39ece771ece7b39ca5b39ece7d1ac27b39dc7b09ece781ace7b39dc7909ece7296c27b39e06909ece7b349f96b3ca5909ece7d1a427b39e06b09ece7
noncomputable def c1895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204052781775) c1895trrl c1895trrr
noncomputable def c1895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 97704009879) c1895trl c1895trr
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122323300274) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0x9f9e73030e6bce7c27427018010e4f0083c3003000), (unpackWindows 18 2 6 0xb347af6af5af7ac6ac5acbe071e55cd1a81a2961d51cc30a007000), c1895t⟩
theorem c1895tlll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlll.values = true := by
  decide +kernel
theorem c1895tllr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tllr.values = true := by
  decide +kernel
theorem c1895tll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122326481292) c1895tlll c1895tllr (by decide +kernel) c1895tlll_closed c1895tllr_closed
theorem c1895tlrl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlrl.values = true := by
  decide +kernel
theorem c1895tlrr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlrr.values = true := by
  decide +kernel
theorem c1895tlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114682553809) c1895tlrl c1895tlrr (by decide +kernel) c1895tlrl_closed c1895tlrr_closed
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31474333553) c1895tll c1895tlr (by decide +kernel) c1895tll_closed c1895tlr_closed
theorem c1895trll_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trll.values = true := by
  decide +kernel
theorem c1895trlr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trlr.values = true := by
  decide +kernel
theorem c1895trl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30930094607) c1895trll c1895trlr (by decide +kernel) c1895trll_closed c1895trlr_closed
theorem c1895trrl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trrl.values = true := by
  decide +kernel
theorem c1895trrr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trrr.values = true := by
  decide +kernel
theorem c1895trr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204052781775) c1895trrl c1895trrr (by decide +kernel) c1895trrl_closed c1895trrr_closed
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 97704009879) c1895trl c1895trr (by decide +kernel) c1895trl_closed c1895trr_closed
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122323300274) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 5621447237
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003cf00fc000c03f20c3fbc003003c4c0313c0c400cc000c0000c00f3030f2
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 2) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 5621447277
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fe0063ae40770008ea972ac0063ae4000766328100018ed5b0000000032810001dab4a055676fb3da857dd8ecf6a00776fb3da801dd8ecf6a000000001800001becc60000063b381c559d8ecf6a15f76fb3da8
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe0c767face54f7dfdafb953df7f6bee5031dfda3b940c77f6ace5031dfda3b953df7f68003811dfba00015694e080004f7d99e00000194e08003f67beb972add9efae5caff67beb900013194e08008031dace
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1971255873209) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb3940c76d3c07763b55373b940c76d3c003f6ad717000e000dc5c003f6637173fdc000308c07763b350f3b94000100c077000050fb3953df67face5031d9fefb940c767f8ee54f7d9fefb953df67f80776fb350f
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1caff67b77772be0061dddcab767b77701fe0021ddd5676fb356f57ddbecd5bdcab0018777559d8ecd5bd5670000c6357dc000318fee54f7db4f3b953df6d3ece54f7db4f3b940c76d5d5f763b356f
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4322082544463) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023547660798) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9efa0c77b3d8018c76bbecf1d9f6ad0011d98c0018000), (unpackWindows 11 3 5 0xe57c07fb95657dcab380777dcab39477280038000), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1971255873209) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4322082544463) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023547660798) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 5621447297
noncomputable def c1898tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15d76773ca8575d6dcf2a00776773ca8551d9dcf2a00775b73ca800000000600000677318000016dce0715475b73ca8
noncomputable def c1898tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ba005b6e410a0016db901fa005b6e40770008da90000000ca040006e632810001b9b4a05caa0016db9
noncomputable def c1898tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95893184) c1898tlll c1898tllr
noncomputable def c1898tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee502dbed200013694e080004f3b99e000e046fae80000065382000fb9e76e5caa6e79db972bbb9e76e40004c65382
noncomputable def c1898tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3940b6e7d800382db9f63b940b6e7da8e54f3bed2eb940b6fb4800802dbed23b953cefb4bae54f3bed2
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810253786834) c1898tlrl c1898tlrr
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72611884473) c1898tll c1898tlr
noncomputable def c1898trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800371701dc000143c0775b7350f01dd9dcd43fae54f3b9f600200b6e7d8ee54f3b9f6a3953cee7d8ee50000403
noncomputable def c1898trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x200b6e93e8e502dba4feb940b6e93c0776773537000fb9b5c5cfd70000b2301dd6dcd4dcee502dba4f
noncomputable def c1898trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055274775) c1898trll c1898trlr
noncomputable def c1898trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x575d6dcd59e1d70000b5b551d6dcd59e1470000b5ba3953cee93fae54f3ba4f551c0002d6d5d70000b5b
noncomputable def c1898trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72bbb9e5dbc10e801676f72a9b9e5dbc10a001676f575d9dcd59c07e800876f72a80059dbdcae801676f
noncomputable def c1898trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462276404583) c1898trrl c1898trrr
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023627475535) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047204366838) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13cec16dee79002d9dcedb9ee6d0011b98c0018000), (unpackWindows 14 3 5 0x10eb95d01fa0851caa0010575caa3807775caa39477280038000), c1898t⟩
theorem c1898tlll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlll.values = true := by
  decide +kernel
theorem c1898tllr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tllr.values = true := by
  decide +kernel
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95893184) c1898tlll c1898tllr (by decide +kernel) c1898tlll_closed c1898tllr_closed
theorem c1898tlrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrl.values = true := by
  decide +kernel
theorem c1898tlrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrr.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810253786834) c1898tlrl c1898tlrr (by decide +kernel) c1898tlrl_closed c1898tlrr_closed
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72611884473) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trll.values = true := by
  decide +kernel
theorem c1898trlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trlr.values = true := by
  decide +kernel
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055274775) c1898trll c1898trlr (by decide +kernel) c1898trll_closed c1898trlr_closed
theorem c1898trrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrl.values = true := by
  decide +kernel
theorem c1898trrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrr.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462276404583) c1898trrl c1898trrr (by decide +kernel) c1898trrl_closed c1898trrr_closed
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023627475535) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047204366838) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 5621447337
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c803f2003c40cf10c3c8f03133cc403cc000c00f30300c4ff31
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf00f33c3cff0fc0f0fc3c30f3fb0003f000cc00f
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1900M : Machine 4 := unpackMachine4 5621447357
noncomputable def c1900tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040006e6328101dd9dcf2a15476773ca8575d9dcf2a00775b73ca8551d6dcf2a0000677318000000000600000337318000016dce0715d75b73ca8
noncomputable def c1900tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caeee79db900000194e09caeee76db9000fb9e76e5caa6e79db901fa005b6e5cae8016db901dc00236a4003ee6cdb972a8005b6e5caa6e76db9
noncomputable def c1900tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115802753) c1900tlll c1900tllr
noncomputable def c1900tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae54edbed23b953cefb4bae502dbed23b953b6fb4a8e54edbed2000e046fae8ee502dbed200013814e080004d9b99e00013cee67a8e502dbed2
noncomputable def c1900tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28e54f3b9f6eb953cee7da8e54edb9f6eb953b6e7d8ee54f3b9f6a3940b6e7dbae502db9f6eb953cefb4800382db9f63b940b6e7d8ee54edb9f6
noncomputable def c1900tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810333871826) c1900tlrl c1900tlrr
noncomputable def c1900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80106370) c1900tll c1900tlr
noncomputable def c1900trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x551d9dceccc07733736433f5c0002c8d5473373b33551d6dceccc0038003717000fb98dc5c0775b7350f01dc000143c077337350f01dd9dcd43c003ee70717
noncomputable def c1900trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae54edba4f3b953cee93fae502dba4f3b953b6e93e8e54edba4feb95366e93cee502dba4f01dd9dcd90cee54d9ba4fa395366e93e8e502dba4f
noncomputable def c1900trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32039712323) c1900trll c1900trlr
noncomputable def c1900trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15473373567575ccdcd59d5d75b73b5b551d9dced6d5d76773b5b551ccdced6d5d73373b5beb953cee93d5470000b5b575c0002d6d5475b73b5b
noncomputable def c1900trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1caa6e7976f72bbb9e5dbdcae801676f72a9b9d9dbdcaeee7676f01fa0021dbdcaa6e6c76f575d6dcd59d5476773567575d9dcd59dcaa001676f
noncomputable def c1900trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462263821671) c1900trrl c1900trrr
noncomputable def c1900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810333870671) c1900trl c1900trr
noncomputable def c1900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023544394755) c1900tl c1900tr
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9e773b6c16dcd9bdcf3b9d800b6773b6e6cdcf7386e6c0011b98c0018000), (unpackWindows 11 3 5 0xe57407eb954575caa3807775caa39477280038000), c1900t⟩
theorem c1900tlll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlll.values = true := by
  decide +kernel
theorem c1900tllr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tllr.values = true := by
  decide +kernel
theorem c1900tll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115802753) c1900tlll c1900tllr (by decide +kernel) c1900tlll_closed c1900tllr_closed
theorem c1900tlrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrl.values = true := by
  decide +kernel
theorem c1900tlrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlrr.values = true := by
  decide +kernel
theorem c1900tlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810333871826) c1900tlrl c1900tlrr (by decide +kernel) c1900tlrl_closed c1900tlrr_closed
theorem c1900tl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80106370) c1900tll c1900tlr (by decide +kernel) c1900tll_closed c1900tlr_closed
theorem c1900trll_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trll.values = true := by
  decide +kernel
theorem c1900trlr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trlr.values = true := by
  decide +kernel
theorem c1900trl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32039712323) c1900trll c1900trlr (by decide +kernel) c1900trll_closed c1900trlr_closed
theorem c1900trrl_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrl.values = true := by
  decide +kernel
theorem c1900trrr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trrr.values = true := by
  decide +kernel
theorem c1900trr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462263821671) c1900trrl c1900trrr (by decide +kernel) c1900trrl_closed c1900trrr_closed
theorem c1900tr_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810333870671) c1900trl c1900trr (by decide +kernel) c1900trl_closed c1900trr_closed
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 2) c1900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023544394755) c1900tl c1900tr (by decide +kernel) c1900tl_closed c1900tr_closed
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 5621447397
noncomputable def c1901tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d97cc6ea15b65331ba801d97cc6ea15265f31ba800014cc5c700765331ba800000000600000533118000017cc46015265331ba8
noncomputable def c1901tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc5d4cb162b600532c4003c5d4cb162a517532c58a90014cb10001988ca0400045c828101d800232a407d8014cb1
noncomputable def c1901tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1901tlll c1901tllr
noncomputable def c1901tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93140a6772800046f989e000e04676c8ec50299dca00011194e08000390538262a598df2c58ade637cb100000194e080003a9989e
noncomputable def c1901tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c502998eedb151be772800382998ee3b140a663b8ec546f9dca3b14ea6772a4c53a99dcadb14ea6772a4c546f9dca
noncomputable def c1901tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736255946) c1901tlrl c1901tlrr
noncomputable def c1901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1901tll c1901tlr
noncomputable def c1901trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d94cc543cec50000403000198b900c076000050f3b151be63ba4c546f98ee3b14ea663ba4c53a998eedb14ea663bb6c546f98ee
noncomputable def c1901trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec53a999473b140a6651e4c50299947db140a6651cfb60000a23000e000d85c003e623617000f172185c076662ea23
noncomputable def c1901trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31775200527) c1901trll c1901trlr
noncomputable def c1901trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1526533155f56d8000294d526662ea5356d998ba94f6c546f9947db14ea6651cec546f994793151be651d5260000a53
noncomputable def c1901trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a5175199d8adc5d466762a598dd99d8a9001466754997cc557d5b65f3155f01f6002199d8ad8014667
noncomputable def c1901trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492051498335) c1901trrl c1901trrr
noncomputable def c1901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526844393799) c1901trl c1901trr
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736254702) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x237cba99053398de2ea0014be634cc731745c80011988c0018000), (unpackWindows 11 3 5 0xc56c07db15256d8a9300766d8a931476280038000), c1901t⟩
theorem c1901tlll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlll.values = true := by
  decide +kernel
theorem c1901tllr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tllr.values = true := by
  decide +kernel
theorem c1901tll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1901tlll c1901tllr (by decide +kernel) c1901tlll_closed c1901tllr_closed
theorem c1901tlrl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlrl.values = true := by
  decide +kernel
theorem c1901tlrr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlrr.values = true := by
  decide +kernel
theorem c1901tlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736255946) c1901tlrl c1901tlrr (by decide +kernel) c1901tlrl_closed c1901tlrr_closed
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1901tll c1901tlr (by decide +kernel) c1901tll_closed c1901tlr_closed
theorem c1901trll_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trll.values = true := by
  decide +kernel
theorem c1901trlr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trlr.values = true := by
  decide +kernel
theorem c1901trl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31775200527) c1901trll c1901trlr (by decide +kernel) c1901trll_closed c1901trlr_closed
theorem c1901trrl_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trrl.values = true := by
  decide +kernel
theorem c1901trrr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trrr.values = true := by
  decide +kernel
theorem c1901trr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492051498335) c1901trrl c1901trrr (by decide +kernel) c1901trrl_closed c1901trrr_closed
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526844393799) c1901trl c1901trr (by decide +kernel) c1901trl_closed c1901trr_closed
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 2) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736254702) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 5621447477
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c3fb00033003c00f10c3c8c031000c003fc3c0c403f2
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 5621447497
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33fc0030c3fb00033003c00f10c3c8c031000c003fc3c0c403f2
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 2) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 5621447537
noncomputable def c1904tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1dca05b73cb072bae9e773ca8533ae9e773ca85328e9e773ca8533ae05b73ca872a8e9e773ca801fae9e773ca801fae05b73ca872a8e05b73ca85328e05b73ca80000005b7389c000000000018000000b6e7118000000cee71180000009e77389c72bae05b73ca8
noncomputable def c1904tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x72994b6e79db9a3954b6e79db9eb954b6e79db9eb95d00016db9000fd00016db9a395d00016db97299d00016db9eb95400016db9000eecee79da9a395400016db9000ee00008da9000000000328100000dce23281000eeb6e79da97299400016db9
noncomputable def c1904tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32756079213744) c1904tlll c1904tllr
noncomputable def c1904tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x551ca002dbed2000070011beba00007dcf3beba0000000065382eb95dcee79db97299dcee79db9000009c465382000fdcee79db9eb954cee79db972994cee79db97299db6e79db9a395db6e79db9eb95db6e79db9a3954cee79db9a395dcee79db9
noncomputable def c1904tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x575ca002db9f6651ca002db9f63f5ca002db9f600007002db9f6675cadcf3bed23b94cdcf3bed2551ca002db9f63f5cadcf3bed2551cadcf3bed2651cadcf3bed2675ca002dbed23f5ca002dbed2575ca002dbed23b94c002dbed2575cadcf3bed2
noncomputable def c1904tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1778777888505554) c1904tlrl c1904tlrr
noncomputable def c1904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1089695358393) c1904tll c1904tlr
noncomputable def c1904trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1dca05b7364700007dce2371701fae00000b23000eecee7150f000ee0000050f000eeb6e7150f00007000037173b94cdcf3b9f6575cadcf3b9f6675cadcf3b9f6651cadcf3b9f63b94c002db9f600007dcf3b9f6551cadcf3b9f63f5cadcf3b9f601dca00000403
noncomputable def c1904trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x72bae00000b5b72a8e00000b5b5328e00000b5b675cadcf3ba4f3f5cadcf3ba4f575cadcf3ba4f3b94cdcf3ba4f551cadcf3ba4f675ca002dba4f3b94c002dba4f3f5ca002dba4f551ca002dba4f651ca002dba4f575ca002dba4f651cadcf3ba4f
noncomputable def c1904trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32756079212103) c1904trll c1904trlr
noncomputable def c1904trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xa395d0001676feb9540001676f729940001676f000fd0000876f72bae9e773567533ae9e773567a39540001676f5328e9e773567533ae05b7356772a8e9e77356701fae05b7356772a8e05b735675328e05b7356772bae05b7356701fae9e773567
noncomputable def c1904trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x7299dcee7976fa395dcee7976feb95dcee7976f72994cee7976fa3954cee7976feb954cee7976f000fdcee7976feb95db6e7976f000fdb6e7976fa395db6e7976feb954b6e7976f7299d0001676fa3954b6e7976f72994b6e7976f7299db6e7976f
noncomputable def c1904trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4144458757138287) c1904trrl c1904trrr
noncomputable def c1904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1464197300882267) c1904trl c1904trr
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818360307104246) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 5 0xdcf3b002dbcee79b6e79000169e77305b73cee71b6e7100008dce230000300000), (unpackWindows 22 4 5 0x7299deb95da395d000fd72994eb954a3954533ae72bae01fae5328e72a8e000ee3b94c675ca575ca3f5ca651ca551ca01dca0000700000), c1904t⟩
theorem c1904tlll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlll.values = true := by
  decide +kernel
theorem c1904tllr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tllr.values = true := by
  decide +kernel
theorem c1904tll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32756079213744) c1904tlll c1904tllr (by decide +kernel) c1904tlll_closed c1904tllr_closed
theorem c1904tlrl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlrl.values = true := by
  decide +kernel
theorem c1904tlrr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlrr.values = true := by
  decide +kernel
theorem c1904tlr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1778777888505554) c1904tlrl c1904tlrr (by decide +kernel) c1904tlrl_closed c1904tlrr_closed
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1089695358393) c1904tll c1904tlr (by decide +kernel) c1904tll_closed c1904tlr_closed
theorem c1904trll_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trll.values = true := by
  decide +kernel
theorem c1904trlr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trlr.values = true := by
  decide +kernel
theorem c1904trl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32756079212103) c1904trll c1904trlr (by decide +kernel) c1904trll_closed c1904trlr_closed
theorem c1904trrl_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trrl.values = true := by
  decide +kernel
theorem c1904trrr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trrr.values = true := by
  decide +kernel
theorem c1904trr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4144458757138287) c1904trrl c1904trrr (by decide +kernel) c1904trrl_closed c1904trrr_closed
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1464197300882267) c1904trl c1904trr (by decide +kernel) c1904trl_closed c1904trr_closed
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 3) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818360307104246) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 5621447557
noncomputable def c1905tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15476773ca8651d9dcf2a15d75b73ca8675d6dcf2a00776773ca801dd6dcf2a15475b73ca800000000600000677318000016dce2719475b73ca8
noncomputable def c1905tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fa005b6e40770008da972a8005b6e5cca0016db90000000ca040006e63281675d9dcf2a00775b73cb001dd9dcf2c00006e71281
noncomputable def c1905tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500931112104) c1905tlll c1905tllr
noncomputable def c1905tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f3b99e000e046fae8000006538200013194e080004e253827329b9e76e5caeee79db9733a005b6e4003ee79db972a9b9e76e5cceee79db9
noncomputable def c1905tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3940b6e7d8ee64f3bed2000e0b6e7d8ee502db9f63b953cefb4a8e54f3bed2a3940b6fb4bae502dbed23b980b6fb4bae54f3bed2
noncomputable def c1905tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023547391698) c1905tlrl c1905tlrr
noncomputable def c1905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970987429305) c1905tll c1905tlr
noncomputable def c1905trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38003717000fb98dc5c077000050f01dd6dcd43c077677350feb953cee7d8ee64f3b9f63b980b6e7d8ee54f3b9f6a3953cee7d8ee50000403
noncomputable def c1905trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb953cee93cee602dba4f3b953cee93e8e54f3ba4f3b940b6e93e8e502dba4f3f5c0002c8c0775b7364701dd9dcd91fae502dba4f
noncomputable def c1905trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055332119) c1905trll c1905trlr
noncomputable def c1905trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x651d9dcd59d5d75b73567675d6dcd59d5476773567675c0002d6d5475b73567551c0002d6d9470000b5b575c0002d6d9475b73567
noncomputable def c1905trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x733bb9e5dbdcaa6e7976f7329b9e5dbdcaeee7976f73280059dbdcae801676f675d9dcd59c07e800876f72a80059dbdcce801676f
noncomputable def c1905trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500931110247) c1905trrl c1905trrr
noncomputable def c1905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023895910991) c1905trl c1905trr
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047204366838) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13cec16dee79002d9dcedb9ee710011b98c0018000), (unpackWindows 16 3 5 0x733ae57407eb99472a8ceb95d7328e551c03b8ee675caa39477280038000), c1905t⟩
theorem c1905tlll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlll.values = true := by
  decide +kernel
theorem c1905tllr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tllr.values = true := by
  decide +kernel
theorem c1905tll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500931112104) c1905tlll c1905tllr (by decide +kernel) c1905tlll_closed c1905tllr_closed
theorem c1905tlrl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlrl.values = true := by
  decide +kernel
theorem c1905tlrr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlrr.values = true := by
  decide +kernel
theorem c1905tlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023547391698) c1905tlrl c1905tlrr (by decide +kernel) c1905tlrl_closed c1905tlrr_closed
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970987429305) c1905tll c1905tlr (by decide +kernel) c1905tll_closed c1905tlr_closed
theorem c1905trll_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trll.values = true := by
  decide +kernel
theorem c1905trlr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trlr.values = true := by
  decide +kernel
theorem c1905trl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055332119) c1905trll c1905trlr (by decide +kernel) c1905trll_closed c1905trlr_closed
theorem c1905trrl_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trrl.values = true := by
  decide +kernel
theorem c1905trrr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trrr.values = true := by
  decide +kernel
theorem c1905trr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500931110247) c1905trrl c1905trrr (by decide +kernel) c1905trrl_closed c1905trrr_closed
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023895910991) c1905trl c1905trr (by decide +kernel) c1905trl_closed c1905trr_closed
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 2) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047204366838) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 5621447597
noncomputable def c1906tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56d97cc6ea15b65331ba801d97cc6ea15265f31ba800014cc5e700765331ba800000000600000533118000017cc46015265331ba8
noncomputable def c1906tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc5f4cb162b600532c4003c5f4cb162a517d32c58a90014cb10001988ca0400045e828101d800232a407d8014cb1
noncomputable def c1906tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1906tlll c1906tllr
noncomputable def c1906tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93140a6772800046f989e000e04676c8ec50299dca00011194e080003d0538262a598df2c58ade637cb100000194e080003e9989e
noncomputable def c1906tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c502998eedb151be772800382998ee3b140a663b8ec546f9dca3b14fa6772a4c53e99dcadb14fa6772a4c546f9dca
noncomputable def c1906tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736255946) c1906tlrl c1906tlrr
noncomputable def c1906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1906tll c1906tlr
noncomputable def c1906trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d94cc543cec50000403000198bd00c076000050f3b151be63ba4c546f98ee3b14fa663ba4c53e998eedb14fa663bb6c546f98ee
noncomputable def c1906trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec53e999473b140a6651e4c50299947db140a6651cfb60000a23000e000d85c003e623617000f17a185c076662fa23
noncomputable def c1906trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31775200527) c1906trll c1906trlr
noncomputable def c1906trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1526533155f56d8000294d526662fa5356d998be94f6c546f9947db14fa6651cec546f994793151be651d5260000a53
noncomputable def c1906trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a517d199d8adc5f466762a598dd99d8a9001466754997cc557d5b65f3155f01f6002199d8ad8014667
noncomputable def c1906trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1492051498335) c1906trrl c1906trrr
noncomputable def c1906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526848588103) c1906trl c1906trr
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763736254702) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x237cbe99053398de2fa0014be634cc7317c5e80011988c0018000), (unpackWindows 11 3 5 0xc56c07db15256d8a9300766d8a931476280038000), c1906t⟩
theorem c1906tlll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlll.values = true := by
  decide +kernel
theorem c1906tllr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tllr.values = true := by
  decide +kernel
theorem c1906tll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1906tlll c1906tllr (by decide +kernel) c1906tlll_closed c1906tllr_closed
theorem c1906tlrl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlrl.values = true := by
  decide +kernel
theorem c1906tlrr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlrr.values = true := by
  decide +kernel
theorem c1906tlr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736255946) c1906tlrl c1906tlrr (by decide +kernel) c1906tlrl_closed c1906tlrr_closed
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1906tll c1906tlr (by decide +kernel) c1906tll_closed c1906tlr_closed
theorem c1906trll_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trll.values = true := by
  decide +kernel
theorem c1906trlr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trlr.values = true := by
  decide +kernel
theorem c1906trl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31775200527) c1906trll c1906trlr (by decide +kernel) c1906trll_closed c1906trlr_closed
theorem c1906trrl_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trrl.values = true := by
  decide +kernel
theorem c1906trrr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trrr.values = true := by
  decide +kernel
theorem c1906trr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1492051498335) c1906trrl c1906trrr (by decide +kernel) c1906trrl_closed c1906trrr_closed
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526848588103) c1906trl c1906trr (by decide +kernel) c1906trl_closed c1906trr_closed
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 2) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763736254702) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 5624695217
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c803f2033c403cd0c3c8cf313fcc4c031000c00f303c0c400f1
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf00f33c3cff0fc0f0fc3c30f3fb0003f000cc00f
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 2) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1908M : Machine 4 := unpackMachine4 5624775217
noncomputable def c1908tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b373ccf2c68cdcf33cb1db293ccf2c4eca4f33cb1a3293ccf2c54ea4f33cb101d800232a40004f3328100016cce27400000032810000000060000066711800001388ca04003cf33cb1
noncomputable def c1908tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb28005b2c54ea0016cb13b28005b2c76cddb33cb153b76ccf2c68ca0016cb13b376ccf2c76ca5b33cb153a96ccf2c4eca5b33cb153b73ccf2c4003db33cb1a3296ccf2c68cddb33cb1
noncomputable def c1908tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3766098279601) c1908tlll c1908tllr
noncomputable def c1908tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d999e77499466679dd201d999e76a80006665382000199e66780038119db200000194e08ec54f33cb93b156ccf2e76cd8016cb13b36005b2c68cd8016cb153b6005b2c40004465382
noncomputable def c1908tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x66d999e67b9db666799ee651999e67b98a702d9dd201d999e67b9d4666799ee66d80b6774994602d9dd275180b677498a76679dd266d999e7749db66679dd201d80b67749db602d9dd2
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011762761170) c1908tlrl c1908tlrr
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33688743089) c1908tll c1908tlr
noncomputable def c1908trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf3ccd85c003db33617000e000d85c076000050f01d999c543c003ce23617629c0b667b99b602d99ee76d80b667b994602d99ee000e0b667b807602d99ee75180b667b8ec50000403
noncomputable def c1908trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x76d80b6693d8a702d9a4f75180b6693c07602d9a4f65180b6693d9b602d9a4f76d999e693dd466679a4f66d999e693c0766679a4f3b153ccdd1cec55b33747651999e693d8a76679a4f
noncomputable def c1908trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1079647406883) c1908trll c1908trlr
noncomputable def c1908trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b296ccd99e8ca5b33667db373ccd99cecdcf33667a3373ccd99d4edcf33667db293ccd99ceca4f33667a3293ccd99ddb60000b5b75180002d6d9b60000b5b01f6002199d4ea4f33667
noncomputable def c1908trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36cd801666753b6005999cecd8016667db28005999d4ea0016667a336005999d4eddb336673b28005999e8cddb3366753a96ccd99cecddb33667db376ccd99e8ca0016667
noncomputable def c1908trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3765171336807) c1908trrl c1908trrr
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736777403227) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694203615726) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16ce679002d6cce799e6710011388c0018000), (unpackWindows 18 3 5 0x14eded9ba336766c07da9d4db294650eca314e76d8cdb1d46328c01d876280038000), c1908t⟩
theorem c1908tlll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlll.values = true := by
  decide +kernel
theorem c1908tllr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tllr.values = true := by
  decide +kernel
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3766098279601) c1908tlll c1908tllr (by decide +kernel) c1908tlll_closed c1908tllr_closed
theorem c1908tlrl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlrl.values = true := by
  decide +kernel
theorem c1908tlrr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlrr.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011762761170) c1908tlrl c1908tlrr (by decide +kernel) c1908tlrl_closed c1908tlrr_closed
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33688743089) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trll.values = true := by
  decide +kernel
theorem c1908trlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trlr.values = true := by
  decide +kernel
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1079647406883) c1908trll c1908trlr (by decide +kernel) c1908trll_closed c1908trlr_closed
theorem c1908trrl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trrl.values = true := by
  decide +kernel
theorem c1908trrr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trrr.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3765171336807) c1908trrl c1908trrr (by decide +kernel) c1908trrl_closed c1908trrr_closed
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736777403227) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694203615726) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 5631047217
noncomputable def c1909tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cf310fcc4ff310c0c4f031000c00031300c40f31
noncomputable def c1909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3f80cfe0f3f803f20c3c80cf20f3c800fe
noncomputable def c1909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1909tll c1909tlr
noncomputable def c1909trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff0f0c000f3003f03c33000fc00300f0cc3c3
noncomputable def c1909trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c33c0ccf0f33cff0f03c3ccf0f0fc3c00cf
noncomputable def c1909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1909trl c1909trr
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1909t⟩
theorem c1909tll_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tll.values = true := by
  decide +kernel
theorem c1909tlr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tlr.values = true := by
  decide +kernel
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1909tll c1909tlr (by decide +kernel) c1909tll_closed c1909tlr_closed
theorem c1909trl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trl.values = true := by
  decide +kernel
theorem c1909trr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909trr.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1909trl c1909trr (by decide +kernel) c1909trl_closed c1909trr_closed
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 5637447217
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c003003b00e300cff20fcb3f200c803003c70f1c0cbff2
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 5653471217
noncomputable def c1911t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c30cf3003b0003cc00cc03200fc800f1000c0303000334000e
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1911t⟩
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  decide +kernel
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 5653479217
noncomputable def c1912t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c000f3003c30030000f0003cc00c000e300c803f20033400300c0c000f1000c8c00e
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1912t⟩
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  decide +kernel
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 5653495217
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33038c30e00fc8cc3230cc8c00e0033400f1033c43c30000c0303000cc0c032
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf3303f3cc33003cc30fcc30f3303c030f3c03cc00f0c03c0c0f0cc3
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 5653511217
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e33038cc3200cc803f2003c400cd000c03030030c0c032
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c30c33003ccc0fcf00f0303c000f3003c300f3303
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 5653519217
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0e33038cc3200fc8c00e00334c032000c03030003c40c32
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f33033003ccc0f00c0f0303cc00f0c03cf00c3303
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 5653583217
noncomputable def c1916tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3da59db100000194e080006e4328100012cc4a040005a5989d000fbb4b2c00765ad2cb8000000006000006772180000e0b4b2c00000003281
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec75ad69763b1dbb5a5d80766774eaa01d8005a5d8ec702d69763b1c0b53aa8ec75ad4eaa00019894e080004b3b91e01d80023aa8ec76ed4eaa
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75912066) c1916tll c1916tlr
noncomputable def c1916trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18e502d6a4b63956b5a92cece8000b2301d96965d1d8e50016a4b000e000d85c003ee436173b14000100c076000050f01d99dc943c003cb31617
noncomputable def c1916trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xec75ad25673b1dbb4959d8eee776b533b3b2ceed4cec702d256763ba0b5ad4d8eedad6b5363959dda92cec54b3ba4b63ba005ad4d8eeeed6b53
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1710855383627) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31783872886) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x12ceed2ce776ddad6b5816b0016cee5bb4ad6902d29663b90c0018000), (unpackWindows 4 3 5 0x3b1c03b00038000), c1916t⟩
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tll.values = true := by
  decide +kernel
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlr.values = true := by
  decide +kernel
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75912066) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trl.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trr.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1710855383627) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31783872886) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 5653591217
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cc00ec000f3003003f4c032000c03030003c403f2
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 5653599217
noncomputable def c1918tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00e33038cc3203cc803f2003c400fd000c03030030c0c032
noncomputable def c1918tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f0c33c03c30cf0cc00fcf00f0f03c000f3003c300f3f03
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1918t⟩
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tl.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tr.values = true := by
  decide +kernel
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 5656695217
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0e0cc3803f20ccc80cf2300380c0d300c80331000c03031003c4cc32
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c30cf3c30cc00f3303f0303ccc0f0c03c000f3003cf00cc0c3
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 5669471217
noncomputable def c1920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334032c0cb0f100c0c3003c40cd
noncomputable def c1920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333f03e3fcbff200f8003
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1920t⟩
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tl.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920tr.values = true := by
  decide +kernel
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 5669495217
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0cc3c33cf0ccfc03330000c3303000cc03f30
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc8c03230cc8c3cd033c4c0cd03334cfcd
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c030f30c3c330f0003300f8c33e33cfb3003
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33cc00fccf0f0fc3cff0cc30f
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 5669551217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f233f7cfd00cb0f103f7c3000c0c3003c70fd
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c003300f00fc0f8c3e3fcbff200fbc3e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 5669575217
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ff65ebbea93fd97aefaa55f65ebbea900017aee27400000032810001b88ca040765ebbea93b260002f83ec502f5db853940bd76e000382f5db00000000060000057711803b140bd76e14e98000be0
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x72bf5df7ec8fffd77dfb201ff5df7ec9ca70008faa000f5df7ec98afd77dfb201d80023ea8000006538200011194e098a70017acd729d7aefaa40760017acd729c005eb358a70008faa
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694195498665) c1923tll c1923tlr
noncomputable def c1923trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14ef8000c23000fb88d85cecf8000c2301d95dc543d4e5000040301d8000143c0038003617729c00627f807600189fe629c00627fbec5577dfbaffff5df7ec8ec5577dfba53955df7ee8ec50000403
noncomputable def c1923trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x57ff7aed9dffffdebb67772bf7aed9dc07fdebb67762bf7aed9dcfffdebb677ffd80bd55bcff602f556f57d80bd55bd8a7000055ffb14005dd5d4e50017757729c000157d8a702f556f
noncomputable def c1923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015053793095) c1923trl c1923trr
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1511786012594) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17aec00b82f5aee3b88c0018000), (unpackWindows 17 3 5 0x7fff57fe7ffdcafb15f01fee5398a77fec57d87fb007629cafb1476280038000), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694195498665) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923trl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trl.values = true := by
  decide +kernel
theorem c1923trr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923trr.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015053793095) c1923trl c1923trr (by decide +kernel) c1923trl_closed c1923trr_closed
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1511786012594) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 5669591217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4032c0cb0f100c0c3003c40fd
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300f00f333f03e3fcbff200f8003
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 5685479217
noncomputable def c1925tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55199dcf2a000802d3ca801d99dcf2a154602d3ca800000000600000677318001d80b4f2a15d602d3ca8
noncomputable def c1925tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfb9e76c58aa5a79db162bb69e76c40005a7981d000e0b4f2c000000032810001b98ca04003da79db1
noncomputable def c1925tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500662676648) c1925tlll c1925tllr
noncomputable def c1925tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b14005bb480004f3b99e01d80023aa80004c6538262bbb9e76c40005a797c100000194e080004f2f382
noncomputable def c1925tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb14005a7d8ec500169f6a314005a7da8c54f3bed2eb14005bb481050016ed23b153cefb4bac54f3bed2
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801660948178) c1925tlrl c1925tlrr
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1925tll c1925tlr
noncomputable def c1925trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000d85c076000050f01d99dcd43fac54f3b9f601d8005a7d8ec54f3b9f6a3153cee7d8ec50000403
noncomputable def c1925trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b153cee93fac50016a4f0414005a93cec50016a4f3b3a0002c8c003da7963f000fb9e58fe8c50016a4f
noncomputable def c1925trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055274519) c1925trll c1925trlr
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62bbb9e59bd8aeda7966f62a9b9e59bd5d6677356701d99dcd59d546677356762a969e59bd5d602d356701d80b4d59d54602d356762ba0002d6fac54f3ba4f62a80002d6e0aa0000b5b82ba0002d6c00802d3567
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801743936079) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061746678) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4f3bdcf369e400b677305a7b98c0018000), (unpackWindows 12 3 5 0x62bac5500082bac551803b0105758aa31476280038000), c1925t⟩
theorem c1925tlll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlll.values = true := by
  decide +kernel
theorem c1925tllr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tllr.values = true := by
  decide +kernel
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500662676648) c1925tlll c1925tllr (by decide +kernel) c1925tlll_closed c1925tllr_closed
theorem c1925tlrl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlrl.values = true := by
  decide +kernel
theorem c1925tlrr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlrr.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801660948178) c1925tlrl c1925tlrr (by decide +kernel) c1925tlrl_closed c1925tlrr_closed
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trll.values = true := by
  decide +kernel
theorem c1925trlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trlr.values = true := by
  decide +kernel
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055274519) c1925trll c1925trlr (by decide +kernel) c1925trll_closed c1925trlr_closed
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801743936079) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061746678) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 5685495217
noncomputable def c1926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc803cd300c8cf320f3c000f1000c00f300c3c00cf1
noncomputable def c1926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03c333cfb0003cc00f33c3
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  decide +kernel
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 5685511217
noncomputable def c1927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d99dcf2a007666d3ca855199b4f2a15d666d3ca801d80b4f2a154602d3ca80000000060000065d318000019dcc6015d602d3ca8
noncomputable def c1927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfb9e76c4003da79db162a969e76c58aeda79db10000e98ca040006e6328157599dcf2a000382d3cb00000000ca040005a7981d
noncomputable def c1927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462007970984) c1927tlll c1927tllr
noncomputable def c1927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb14005bb480760008eaa3b14005bb4a8c50016ed200013cc0e080004f2e99e62bbb9e76c4000006538200013194e080004f3b99e
noncomputable def c1927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7600169f63b14005a7da8c500169f6eb14005a7da8c54f3bed2a3153cdbb4bac54f36ed23b153cefb4bac54f3bed2
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015037521618) c1927tlrl c1927tlrr
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1927tll c1927tlr
noncomputable def c1927trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000d85c076000050f01d9974d43c076677350fa3153cee7dbac54f3b9f6a3153cda7dbac54f369f63b153cee7d8ec50000403
noncomputable def c1927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ac50016a4f000fb9e5d0cec54f2ea4fa314005a93d8aa6e79b3b000fb98d85cece8000b2362a969e6cec003da79743
noncomputable def c1927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000748567) c1927trll c1927trlr
noncomputable def c1927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62bbb9e6d6d8aa5a79b5b62bb69e6d6d8aa6e79b5beb153cee93d8aa0000b5beb153cda93cec54f3ba4fa3153cee93d8ae8000b5b
noncomputable def c1927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18aeee7966f62a969e59bd8aeda7966f62a9b9e59bd546677356757580b4d59d54666d356757599b4d59d5d66773567
noncomputable def c1927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1461902456167) c1927trrl c1927trrr
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801743915599) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015037520374) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x279dee79b4f33cd800b6773cda60b4f2e9cf2edcc6e98c0018000), (unpackWindows 10 3 5 0x18aeb1545758aa30076758aa31476280038000), c1927t⟩
theorem c1927tlll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlll.values = true := by
  decide +kernel
theorem c1927tllr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tllr.values = true := by
  decide +kernel
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462007970984) c1927tlll c1927tllr (by decide +kernel) c1927tlll_closed c1927tllr_closed
theorem c1927tlrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrl.values = true := by
  decide +kernel
theorem c1927tlrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlrr.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015037521618) c1927tlrl c1927tlrr (by decide +kernel) c1927tlrl_closed c1927tlrr_closed
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trll.values = true := by
  decide +kernel
theorem c1927trlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trlr.values = true := by
  decide +kernel
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000748567) c1927trll c1927trlr (by decide +kernel) c1927trll_closed c1927trlr_closed
theorem c1927trrl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrl.values = true := by
  decide +kernel
theorem c1927trrr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trrr.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1461902456167) c1927trrl c1927trrr (by decide +kernel) c1927trrl_closed c1927trrr_closed
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801743915599) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015037520374) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 5685519217
noncomputable def c1928tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d97cc6ea00763a91ba85498ea46ea15b63a91ba801d80a46ea15260291ba8000000006000003a9118000017cc46015b60291ba8
noncomputable def c1928tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18add237cb1000148ddc74003d237cb162a548df2c4000522328156d97cc6ea00038291bb00000000ca040006623281
noncomputable def c1928tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453409377192) c1928tlll c1928tllr
noncomputable def c1928tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9314005372800046f989e01d800236a8ec50014dca00011194e080005dc838262a598df2c58ade637cb100000194e080005dd489e
noncomputable def c1928tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c500148eedb151be7728ec500148ee931400523b8ec546f9dca3b15775372a4c55dd4dcadb15775372a4c546f9dca
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763733614026) c1928tlrl c1928tlrr
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1928tll c1928tlr
noncomputable def c1928trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80a4543cec5000040300011bb900c076000050f3b151be63ba4c546f98ee3b1577523ba4c55dd48eedb1577523bb6c546f98ee
noncomputable def c1928trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c50014947000f1bba88cec500149479314005251c003e62361701d97cc543c0038003617000f488d85cecd8000a23
noncomputable def c1928trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31736796431) c1928trll c1928trlr
noncomputable def c1928trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc6eea5362a4000294d8ad8000a5362a51bba94e4c546f99479315775251f6c55dd49473b151be651f6c546f9947
noncomputable def c1928trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a548dd99d8add23766762a598dd99d5265f3155f56d80a4557d5263a9155f56d8ea4557d5b65f3155f
noncomputable def c1928trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453312251231) c1928trrl c1928trrr
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015052847431) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675468014) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46f9cc6f48deeea0014be62ea44148c6eecc47488c0018000), (unpackWindows 10 3 5 0x18adb15256d8a9300766d8a931476280038000), c1928t⟩
theorem c1928tlll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlll.values = true := by
  decide +kernel
theorem c1928tllr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tllr.values = true := by
  decide +kernel
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453409377192) c1928tlll c1928tllr (by decide +kernel) c1928tlll_closed c1928tllr_closed
theorem c1928tlrl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlrl.values = true := by
  decide +kernel
theorem c1928tlrr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlrr.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763733614026) c1928tlrl c1928tlrr (by decide +kernel) c1928tlrl_closed c1928tlrr_closed
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trll.values = true := by
  decide +kernel
theorem c1928trlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trlr.values = true := by
  decide +kernel
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31736796431) c1928trll c1928trlr (by decide +kernel) c1928trll_closed c1928trlr_closed
theorem c1928trrl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trrl.values = true := by
  decide +kernel
theorem c1928trrr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trrr.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453312251231) c1928trrl c1928trrr (by decide +kernel) c1928trrl_closed c1928trrr_closed
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015052847431) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675468014) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 5685559217
noncomputable def c1929t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cc03ec000f300300ff4c032000c030f0003c403f2
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1929t⟩
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  decide +kernel
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1930M : Machine 4 := unpackMachine4 5685575217
noncomputable def c1930tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x3b14e9e773ca872bac9e773ca83b3ac9e773ca872a8c9e773ca83b14e002d3ca862a8c9e773ca862bac9e773ca872bac002d3ca872a8c002d3ca862bac002d3ca800000dcf31180000000000018000000b4f3118062a8c002d3ca83b3ac002d3ca8
noncomputable def c1930tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa3154cee79db1eb154cee79db15395d05a79db1a315d05a79db1eb15d05a79db101d9d05a79db1eb15405a79db100000cee7989da315405a79db1000009e623281000079e773cb000000000032810000005a7989d5395405a79db1
noncomputable def c1930tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30067735728) c1930tlll c1930tllr
noncomputable def c1930tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x629ca00016ed25758a00016ed26758a00016ed2000ecdcf3beaa000ec00008eaa000ecb4f3beaa5518a00016ed2000000006538201d8a05a79db901d8acee79db95395dcee79db1a315dcee79db1eb15dcee79db101d9dcee79db100000cc465382
noncomputable def c1930tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5518ab4f3b9f65758ab4f3b9f6629ca000169f65758a000169f66758a000169f6000ec000169f6629cadcf3bed25758adcf3bed26758adcf3bed2629cab4f3bed25758ab4f3bed26758ab4f3bed25518adcf3bed25518a000169f6
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1497031066762962) c1930tlrl c1930tlrr
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1470411294875057) c1930tll c1930tlr
noncomputable def c1930trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x1d8a05a79747000079e62361701d9d00000b23000ecdcf3150f000ec0000050f000ecb4f3150f0000700003617000ecdcf3b9f66758adcf3b9f6629cadcf3b9f65518adcf3b9f6629cab4f3b9f6000ecb4f3b9f65758adcf3b9f601d8a00000403
noncomputable def c1930trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xa315400000b5beb15400000b5b6758adcf3ba4f5518adcf3ba4f5758adcf3ba4f629cadcf3ba4f6758ab4f3ba4f5518ab4f3ba4f5758ab4f3ba4f6758a00016a4f5518a00016a4f5758a00016a4f629ca00016a4f629cab4f3ba4f
noncomputable def c1930trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32482013976391) c1930trll c1930trlr
noncomputable def c1930trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x72bac9e7735673b3ac9e77356772a8c9e7735673b14e002d356762a8c9e77356762bac9e77356772bac002d356772a8c002d356762bac002d35675395d00000b5ba315d00000b5beb15d00000b5b62a8c002d35673b3ac002d3567
noncomputable def c1930trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x5395dcee7966f01d9dcee7966fa315dcee7966feb154cee7966f53954cee7966feb15dcee7966f01d9d05a7966feb15d05a7966f5395d05a7966f5395405a7966fa315405a7966feb15405a7966fa315d05a7966fa3154cee7966f
noncomputable def c1930trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039376154309991) c1930trrl c1930trrr
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1470407823592283) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818088462072310) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xdcf3bb4f3bcee7905a79000169e773002d3dcf31b4f319e6230000300000), (unpackWindows 21 4 5 0x1d9d5395deb15da315d53954eb154a31543b14e3b3ac72bac62bac72a8c62a8c000ec629ca6758a5758a5518a01d8a0000700000), c1930t⟩
theorem c1930tlll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlll.values = true := by
  decide +kernel
theorem c1930tllr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tllr.values = true := by
  decide +kernel
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30067735728) c1930tlll c1930tllr (by decide +kernel) c1930tlll_closed c1930tllr_closed
theorem c1930tlrl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlrl.values = true := by
  decide +kernel
theorem c1930tlrr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlrr.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1497031066762962) c1930tlrl c1930tlrr (by decide +kernel) c1930tlrl_closed c1930tlrr_closed
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1470411294875057) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trll_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trll.values = true := by
  decide +kernel
theorem c1930trlr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trlr.values = true := by
  decide +kernel
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32482013976391) c1930trll c1930trlr (by decide +kernel) c1930trll_closed c1930trlr_closed
theorem c1930trrl_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trrl.values = true := by
  decide +kernel
theorem c1930trrr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trrr.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039376154309991) c1930trrl c1930trrr (by decide +kernel) c1930trrl_closed c1930trrr_closed
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1470407823592283) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 3) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818088462072310) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 5685591217
noncomputable def c1931tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dd9dcf2a00766773ca855199dcf2a15d66773ca855180b4f2a15d602d3ca800000000600000677318001d80b4f2a007702d3ca8
noncomputable def c1931tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ee79db172a969e76c58aeda79db172bb69e76c4003da79db10000000ca040006e63281000169e62758aa5a79db1
noncomputable def c1931tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942488752) c1931tlll c1931tllr
noncomputable def c1931tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4f3b99e00000194e080004c6538200013cc4e08003da79db972a9b9e76c58aeee79db172bbb9e76c4003ee79db9
noncomputable def c1931tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec500169f6a3153cefb4bac54f3bed23b953cefb48ee50016ed23b14005bb4a8c50016ed2eb14005bb48ec54f3bed2
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675420330) c1931tlrl c1931tlrr
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695017311665) c1931tll c1931tlr
noncomputable def c1931trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d99dcd43cee54f3b9f63b14000100c076000050f3b153cee7da8c54f3b9f6eb14005a7d8ee500169f601d8005a7dbac54f3b9f6
noncomputable def c1931trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28c54f3ba4feb14005a93cee50016a4f3b153cee93c003ee79747000fb98d85cece8000b23000f69e5d1e8c50016a4f
noncomputable def c1931trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537943) c1931trll c1931trlr
noncomputable def c1931trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1546677356755180b4d59d5d602d356701dc0b4d59d8ae8000b5b3b953cee93d8aa0000b5b72a80002d6dcae8000b5b
noncomputable def c1931trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1caeee7966f62a9b9e59bdcaa6e7966f62bbb9e59bd8aeda7966f01dd9dcd59d8aa5a7966f72a969e59bdcaeda7966f
noncomputable def c1931trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500662674791) c1931trrl c1931trrr
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4038694517327) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2801660946934) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4f3bdcf369e400b677305a7b98c0018000), (unpackWindows 14 3 5 0x1caeb15d72a8c5500772bac551803b0ee5758aa31476280038000), c1931t⟩
theorem c1931tlll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlll.values = true := by
  decide +kernel
theorem c1931tllr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tllr.values = true := by
  decide +kernel
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942488752) c1931tlll c1931tllr (by decide +kernel) c1931tlll_closed c1931tllr_closed
theorem c1931tlrl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlrl.values = true := by
  decide +kernel
theorem c1931tlrr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlrr.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675420330) c1931tlrl c1931tlrr (by decide +kernel) c1931tlrl_closed c1931tlrr_closed
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695017311665) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trll.values = true := by
  decide +kernel
theorem c1931trlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trlr.values = true := by
  decide +kernel
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537943) c1931trll c1931trlr (by decide +kernel) c1931trll_closed c1931trlr_closed
theorem c1931trrl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trrl.values = true := by
  decide +kernel
theorem c1931trrr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trrr.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500662674791) c1931trrl c1931trrr (by decide +kernel) c1931trrl_closed c1931trrr_closed
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4038694517327) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2801660946934) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 5685599217
noncomputable def c1932tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d97cc6ea00763e91ba85498fa46ea15b63e91ba801d80a46ea15260291ba8000000006000003e9118000017cc46015b60291ba8
noncomputable def c1932tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18add237cb1000148dde74003d237cb162a548df2c4000522328156d97cc6ea00038291bb00000000ca040006623281
noncomputable def c1932tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453409377192) c1932tlll c1932tllr
noncomputable def c1932tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9314005372800046f989e01d800236a8ec50014dca00011194e080005de838262a598df2c58ade637cb100000194e080005df489e
noncomputable def c1932tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c500148eedb151be7728ec500148ee931400523b8ec546f9dca3b1577d372a4c55df4dcadb1577d372a4c546f9dca
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3763733614026) c1932tlrl c1932tlrr
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046707377) c1932tll c1932tlr
noncomputable def c1932trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d80a4543cec5000040300011bbd00c076000050f3b151be63ba4c546f98ee3b1577d23ba4c55df48eedb1577d23bb6c546f98ee
noncomputable def c1932trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c50014947000f1bbe88cec500149479314005251c003e62361701d97cc543c0038003617000f488d85cecd8000a23
noncomputable def c1932trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31740990735) c1932trll c1932trlr
noncomputable def c1932trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18adc6efa5362a4000294d8ad8000a5362a51bbe94e4c546f9947931577d251f6c55df49473b151be651f6c546f9947
noncomputable def c1932trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ade63766762a548dd99d8add23766762a598dd99d5265f3155f56d80a4557d5263e9155f56d8fa4557d5b65f3155f
noncomputable def c1932trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453312251231) c1932trrl c1932trrr
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015052978503) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31675468014) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46f9cc6f48deefa0014be62fa44148c6efcc47488c0018000), (unpackWindows 10 3 5 0x18adb15256d8a9300766d8a931476280038000), c1932t⟩
theorem c1932tlll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlll.values = true := by
  decide +kernel
theorem c1932tllr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tllr.values = true := by
  decide +kernel
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453409377192) c1932tlll c1932tllr (by decide +kernel) c1932tlll_closed c1932tllr_closed
theorem c1932tlrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrl.values = true := by
  decide +kernel
theorem c1932tlrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlrr.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3763733614026) c1932tlrl c1932tlrr (by decide +kernel) c1932tlrl_closed c1932tlrr_closed
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046707377) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trll.values = true := by
  decide +kernel
theorem c1932trlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trlr.values = true := by
  decide +kernel
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31740990735) c1932trll c1932trlr (by decide +kernel) c1932trll_closed c1932trlr_closed
theorem c1932trrl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrl.values = true := by
  decide +kernel
theorem c1932trrr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trrr.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453312251231) c1932trrl c1932trrr (by decide +kernel) c1932trrl_closed c1932trrr_closed
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015052978503) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31675468014) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 5688647217
noncomputable def c1933tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b2e093eac60c8024fab1bb20093eac4003824fab10000000060000000032810000fabca04ec8024fab1
noncomputable def c1933tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2efabeac4ecbbeafab1832efabeac60c83eafab1bb2e093eac4003beafab13b20fabeac6ec83eafab1
noncomputable def c1933tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2253652294321) c1933tlll c1933tllr
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1d927d5f7990600127de65d80049f7997655f5bc201d957d6f0990655f5bc201d80049f7990649f5bc265d8004af0807649f5bc201d80022ea800055e5382000127d5e7800055f579e6418004af0997649f5bc2
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x641957d60fd97649f583f01d957d60fc07649f583f6418004a0fd976001283f641927d60fc003beaf61701d8000143c003800361765d957d5f7997649f57de01d957d5f7990655f57de3b14000100cecb8000923
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb2efabd95cecbbeaf657832efabd95e0c83eaf657bb2e093d95cec83eaf657bb20fabd95cecb824f6578320093d95eec8024f657bb2e000252e0c8000094bbb20000252e0cb800094b3b20093d95e0cb824f657
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749752436799) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719675082718) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157d64fa80127d5e093c0018000), (unpackWindows 11 3 5 0x1765e0cb9d97bb210640ec832ec641803b00038000), c1933t⟩
theorem c1933tlll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlll.values = true := by
  decide +kernel
theorem c1933tllr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tllr.values = true := by
  decide +kernel
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2253652294321) c1933tlll c1933tllr (by decide +kernel) c1933tlll_closed c1933tllr_closed
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749752436799) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719675082718) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 5826255237
noncomputable def c1934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3370f1033400c00c0c3003c43f2
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  decide +kernel
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 5826255257
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f200c40f100c0c3000330f1
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 5826255277
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd003300c00c0c30f0c00f1
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf3fcbff200c83f2cfc8033
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 5826255337
noncomputable def c1937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2f03c400cdc033400f1c03c43030000c3003000030c0f1
noncomputable def c1937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33ff3f2c00cf33f2f0fc833f23cfc8c00f
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1937t⟩
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  decide +kernel
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 5826255357
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf203370cd03cb03103c400c00c0c3000c70f1
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fffc80330fcb3f23fcb033
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 5826255377
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd333700c03c7c3000c0c3000330f1
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03cff2ffc83f230cbc32cfc8033
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 5826255477
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd00f303c00c0c30f0c00f1
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf3fcbff230c83f2cfc8033
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 5826255537
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1003c700f100fc700f0000c03030003c0003c
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc8c3f2f0fc803f2f0fc400cdc033703f2
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffffc80033c00cf3ff233fcbcff20ffc8fff2
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 5826255557
noncomputable def c1942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8033c3370f1033403c00c0c3003c43f2
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1942t⟩
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  decide +kernel
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 5826255577
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203370cd03c80f100c0c3000f30f1
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 5826263217
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f203c70f100c0c3000c400d
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 5829471217
noncomputable def c1945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf0038ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  decide +kernel
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 5832671217
noncomputable def c1946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd03cb0f203c70f100c0c3000c40cd
noncomputable def c1946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c0333fcbff2003b033
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1946t⟩
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tl.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946tr.values = true := by
  decide +kernel
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 1) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 5835871217
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf003b00ecfc8ff2ffc8033
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 5839071217
noncomputable def c1948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf0038ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1948t⟩
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  decide +kernel
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 5845471217
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f20033700cd00fcb00f1303c43030000c30030003c7c0f1
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33c000ec00ccf3f20cfcb33f2fcfc8c00f
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 2) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 5848671217
noncomputable def c1950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3340f2c3c80f1c3c403100c0c30c0c40cd
noncomputable def c1950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0f0038033cfc8ff2ffcb033
noncomputable def c1950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1950tl c1950tr
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950tl_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tl.values = true := by
  decide +kernel
theorem c1950tr_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950tr.values = true := by
  decide +kernel
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1950tl c1950tr (by decide +kernel) c1950tl_closed c1950tr_closed
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 5851871217
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323337ccd00cb0f10337c3000c0c3003c70cd
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03c00ec038ff20fcb3f2ffc8033
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 5855071217
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc800ec0cf3f2c3343f2c3c403030c00f10334ff2
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 5861471217
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 5864671217
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203370cd33340f1c3c7c3000c0c3030c4c0d
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f03e03fbff2cfc8ff200fb0fe
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 5867871217
noncomputable def c1955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf00fb03ecfc8ff2ffc8033
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  decide +kernel
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 5871071217
noncomputable def c1956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333f03e3fcbff200f8033
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tl.values = true := by
  decide +kernel
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 5877471217
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc700f0000c03030003c000f1
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcbc3f203fcb03f20033700cd00fc8c3f2
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f000f80033c00ccfff2f3fc83ff2cffcbfff2
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 5880671217
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00f8ff2ffc80330fc80cdc3340f100c0c30c3c73f2
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 5883871217
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3340f2c3cb0f100c0c3003c40cd
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c0333fcbff200fb033
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 5826279217
noncomputable def c1960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00ccff2ffc800f0fc80cdc3340f100c0c30c3c73f2
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1960t⟩
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  decide +kernel
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 5826303397
noncomputable def c1961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c331f0cc40331000c03030cc0330331
noncomputable def c1961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbccf20f3cb0cf20033700cd033c8ccf2
noncomputable def c1961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1961tll c1961tlr
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33ff30f0c33f330ff003c330f3cc3fc0f3c00ccc0f330fcbfcf200fcb03f2f0fc8c00f
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1961t⟩
theorem c1961tll_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tll.values = true := by
  decide +kernel
theorem c1961tlr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tlr.values = true := by
  decide +kernel
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1961tll c1961tlr (by decide +kernel) c1961tll_closed c1961tlr_closed
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 5826303597
noncomputable def c1962tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f130cc7c331003c40331000c03030cc0f30331
noncomputable def c1962tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c83cf2cf3c8ccf2c03340cf2c33cbccf2
noncomputable def c1962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1962tll c1962tlr
noncomputable def c1962trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc00ccc0f3f03cfc3f200fcb03f230fc80033
noncomputable def c1962trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc0cf0c33ff30f0cc3f330f3cc3cc0cf
noncomputable def c1962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1962trl c1962trr
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1962t⟩
theorem c1962tll_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tll.values = true := by
  decide +kernel
theorem c1962tlr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tlr.values = true := by
  decide +kernel
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1962tll c1962tlr (by decide +kernel) c1962tll_closed c1962tlr_closed
theorem c1962trl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962trl.values = true := by
  decide +kernel
theorem c1962trr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962trr.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1962trl c1962trr (by decide +kernel) c1962trl_closed c1962trr_closed
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 5826311257
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332c3343323cc80f1c3c7c0c00c0c30c0c40cd
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3cf00ff03c033c0ccff20fcb3f2ffc8cf3
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 5826311297
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0cd0ccb33203c70f100c0c30f0300cd
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccf00cf033cfc8ff2ffc8cf3
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 1) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 5826311337
noncomputable def c1965tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1ca6967d2074a100029a544a154a28a28f1285558a28a3c4a155a58a28f0000058a6961c4a154000a28f0000029a583000000000000c012309000003004a15400002831285500a28a3c
noncomputable def c1965tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d200a6968400748a29a5a11231158a28f6848c45a58a3da001d529a58a7c48c44000a3da1231100a28f681d284a28a695074a158a29a540001da58a6951231128a28f68
noncomputable def c1965tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128234849213012) c1965tll c1965tlr
noncomputable def c1965trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x748a3dc84c8748c000009030000160c51c08000059f607020074800dc84c8748c28a3dc451d231628f7114748c0000dc2500001a583140400006967d81d1d230028f7114000000314702
noncomputable def c1965trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74a128a3d5731d285628f55cc00076967d5631d284000355cc74a100a3d5731d230029a456c748c28a6915b00748a696303c00070000d2170001da583485c748c58a6915b
noncomputable def c1965tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001454763023) c1965trl c1965trr
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x6967d629a28a68029a29a59628f28a3c028f69629628a28a28028a00029a5830000c0000), (unpackWindows 5 3 6 0x74a100748748c0001c0000), c1965t⟩
theorem c1965tll_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tll.values = true := by
  decide +kernel
theorem c1965tlr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tlr.values = true := by
  decide +kernel
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128234849213012) c1965tll c1965tlr (by decide +kernel) c1965tll_closed c1965tlr_closed
theorem c1965trl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trl.values = true := by
  decide +kernel
theorem c1965trr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965trr.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001454763023) c1965trl c1965trr (by decide +kernel) c1965trl_closed c1965trr_closed
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 5826311397
noncomputable def c1966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc83f20ccb3323ccb0f10337c0c00c0c3003c70cd
noncomputable def c1966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc0cccf33fcbff200cfcf3
noncomputable def c1966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1966tl c1966tr
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1966t⟩
theorem c1966tl_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tl.values = true := by
  decide +kernel
theorem c1966tr_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966tr.values = true := by
  decide +kernel
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1966tl c1966tr (by decide +kernel) c1966tl_closed c1966tr_closed
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1967M : Machine 4 := unpackMachine4 5826311537
noncomputable def c1967tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x700b6557500c38e8400002d94c30e38e00b65574e2140c3802d955d3840c38e00b65574e0e38e3802d955d380000006552d95470e3a14c000000b0c1d08530000002c30e38e240000003000000000000000c00740c2400000030000000054b6550c00740c3802d955d38
noncomputable def c1967tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1d03000000da2530e38e0000036894000000b6550c5010001d00002d9561000000000000c5010000002d955d5875030e38000b6558430e38e0002d9561000074c02d954b7400742100000b653000001cb6552d94c0001d354b6552dd0e38e38000b65584
noncomputable def c1967tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1024824276802525516) c1967tlll c1967tllr
noncomputable def c1967tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d00000da84c8000741955d7e1320000006550c51c08e38e38b65575f390000000000c51c08000001955d5870240c38e2d955d7ce4740c38b65575f3985030e2d955d7ce4e85030b65575f3900740c2d955d7ce4c85030b65575f3942140c2d955d7ce4c38e38b65575f39
noncomputable def c1967tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x740c39955d7e13a85030e65575f84e8e85031955d7e13a00740c65575f84e8c85031955d7e13a42140c65575f84e9030e3800036a13a30e38e0000da84e8742141955d7e13230e85065575f84c8e3a141955d7e13285085065575f84c8e38e3800036a13a
noncomputable def c1967tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1167017352489328946) c1967tlrl c1967tlrr
noncomputable def c1967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1024819054122162725) c1967tll c1967tlr
noncomputable def c1967trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x40c38e00b65538bce38e3802d954e2f40c38e00000038bc00001c00000d0170000072d9543405ce38e38000000e2f0001d000b655303ce38e380000009030001d0000000303c01d03000000090330e38e65575f84e8e38e39955d7e13a30e38e000000240c00074152d954c0f
noncomputable def c1967trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xc38e39954b64e5738e38e6552d9395ce85031954b64e5700740c6552d9395cc85031954b64e5742140c6552d9395d085030000b64e5730e38e0002d9395cc85030000b64e5738e38e54b65538bc01d030000b64e573a140c0002d9395ce38e38000b64e57
noncomputable def c1967trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1166682533343350319) c1967trll c1967trlr
noncomputable def c1967trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d085000b65531de14214002d954c7730e85000b65531dc01d08400000d36b40c85000b65531dce3a14002d954c7730e3a10000034dae140c38b6552ce6738e38e2d954b399ce38e3800002ce671d030e00000b399e140c3800002ce671d030e2d954b399ce38e8400000d36b
noncomputable def c1967trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xe85084b6557507f4214212d955d41fc01d084b6557507f30e3a12d955d41fce38e84b6557507f3214212d955d41fc740c84b6557507f8503212d955d41fc74214152d954c7730e85054b65531dce3a14152d954c7785085054b65531dd030e84b6557507f
noncomputable def c1967trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1167017334634007671) c1967trrl c1967trrr
noncomputable def c1967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1973090210651) c1967trl c1967trr
noncomputable def c1967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1166682551198671162) c1967tl c1967tr
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 6 0x2d955d6552d90002d954b65500b6552d954b00000b2d9543000003000000), (unpackWindows 26 4 6 0x4214213a142132142100742138e3a130e3a140c3a18503211d03218508501d085038e85030e85040c8500001d038e38e30e38e40c38e85030e1d030e42140c3a140c32140c00740c000007000000), c1967t⟩
theorem c1967tlll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlll.values = true := by
  decide +kernel
theorem c1967tllr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tllr.values = true := by
  decide +kernel
theorem c1967tll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024824276802525516) c1967tlll c1967tllr (by decide +kernel) c1967tlll_closed c1967tllr_closed
theorem c1967tlrl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlrl.values = true := by
  decide +kernel
theorem c1967tlrr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlrr.values = true := by
  decide +kernel
theorem c1967tlr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1167017352489328946) c1967tlrl c1967tlrr (by decide +kernel) c1967tlrl_closed c1967tlrr_closed
theorem c1967tl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024819054122162725) c1967tll c1967tlr (by decide +kernel) c1967tll_closed c1967tlr_closed
theorem c1967trll_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trll.values = true := by
  decide +kernel
theorem c1967trlr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trlr.values = true := by
  decide +kernel
theorem c1967trl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1166682533343350319) c1967trll c1967trlr (by decide +kernel) c1967trll_closed c1967trlr_closed
theorem c1967trrl_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trrl.values = true := by
  decide +kernel
theorem c1967trrr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trrr.values = true := by
  decide +kernel
theorem c1967trr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1167017334634007671) c1967trrl c1967trrr (by decide +kernel) c1967trrl_closed c1967trrr_closed
theorem c1967tr_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1973090210651) c1967trl c1967trr (by decide +kernel) c1967trl_closed c1967trr_closed
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 3) c1967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1166682551198671162) c1967tl c1967tr (by decide +kernel) c1967tl_closed c1967tr_closed
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 5826311597
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0cd0ccb33203c70f100c0c30f0f00cd
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3c03cccfffc80330fcb3f23fc8cf3
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 5826319237
noncomputable def c1969tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc333f03cfc3f3f00c3c330f0000c300300c0c033f0
noncomputable def c1969tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc0f30c0cc0c33330cc3003000ccfffc0000cc003300cc
noncomputable def c1969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1969tlll c1969tllr
noncomputable def c1969tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1f03c73fcc003c700f1c3f30cfcc0cf3333cc03f303fcc
noncomputable def c1969tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff370fcd33f37cfcd30f37c3cdc033403cdc0f340fcd
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1969tlrl c1969tlrr
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1969tll c1969tlr
noncomputable def c1969trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f2c00cc33f2ccfc8f3f2c0fc8c3f23ff37ffcd00fcbc3f2
noncomputable def c1969trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccfcf330fccf3f3303ccf0f33c0cccc333f0ccccf33
noncomputable def c1969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1969trll c1969trlr
noncomputable def c1969trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00f03c3ccff3f3fccc00ff0fcc0ff300fcf03f330fcf0ff3
noncomputable def c1969trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cfcfc3cff0f33c3fcf0f0fc3fff0f
noncomputable def c1969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200463) c1969trrl c1969trrr
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1969t⟩
theorem c1969tlll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlll.values = true := by
  decide +kernel
theorem c1969tllr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllr.values = true := by
  decide +kernel
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1969tlll c1969tllr (by decide +kernel) c1969tlll_closed c1969tllr_closed
theorem c1969tlrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrl.values = true := by
  decide +kernel
theorem c1969tlrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrr.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1969tlrl c1969tlrr (by decide +kernel) c1969tlrl_closed c1969tlrr_closed
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trll.values = true := by
  decide +kernel
theorem c1969trlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlr.values = true := by
  decide +kernel
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1969trll c1969trlr (by decide +kernel) c1969trll_closed c1969trlr_closed
theorem c1969trrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrl.values = true := by
  decide +kernel
theorem c1969trrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrr.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200463) c1969trrl c1969trrr (by decide +kernel) c1969trrl_closed c1969trrr_closed
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 5826319337
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x54a69f600185d53d5295000180d529a5c00060f54a6971231154f54f280000000000c0123090000030048c4400d53ca0061700354a54
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x748c3d53dc4500000a69f1404748c0000dc251d230354f711401e154f555701d284354f55c074a13d53d5700078400d555c000000000c501
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128234838611312) c1970tll c1970tlr
noncomputable def c1970trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x729a7d2171d2300000240c01d200000c0f0001c0003485c0000003147020074953d5721400070d555c850001cf5557214000069f14702
noncomputable def c1970trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d254a68c7f1d230f54a45ac00180d55577300060f5555dcc00073d57214b0074800dc84cc01d254f721330001c355c852c748c0d52916b
noncomputable def c1970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431771167) c1970trl c1970trr
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001458257029) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x29a7d529a3d554355554f5400d53d53c354f3d528354a0000c0000), (unpackWindows 5 3 6 0x1800748748c0001c0000), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128234838611312) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970trl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trl.values = true := by
  decide +kernel
theorem c1970trr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970trr.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431771167) c1970trl c1970trr (by decide +kernel) c1970trl_closed c1970trr_closed
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001458257029) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 5826319537
noncomputable def c1971tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf0f80039e801fe01ce7a18cf80039e8002d39af3500004d79ed8733e000e7a016a8e735cc05ab39cd7320c48000180000000006018c4800018005aa01cd73000b0e6bcd4
noncomputable def c1971tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x633f39ce7a1ccfce739e873be39ce7a0f0f8e739e801ff39ce7a1ccf8e739e8833e39ce7a007f8e739e8733e01ce7a1cef80739e8633e39ce7a18ef8e739e8
noncomputable def c1971tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704968272360) c1971tlll c1971tllr
noncomputable def c1971tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739801cf5f40780073d7d3c18000f4958c60073d7d731801cf5f40002f3d2816318000f494f0fce739e863bf39ce7a1cefce739e80000000ca05cc60003d25
noncomputable def c1971tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x639d39cf5f40784e73d7d739939cf5f4f064e73d7d831d39cf5f4003ce73d7d631939cf5f5ce60e73d7d631839cf5f5cc60e73d7d639c39cf5f5cc64e73d7d
noncomputable def c1971tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954678653) c1971tlrl c1971tlrr
noncomputable def c1971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254805875176) c1971tll c1971tlr
noncomputable def c1971trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c7007372f831c39cdcbc003af3d81701e0000183c0038003817000139eac7d8c6000060f7318000183dcc6000048300019e94e098c600004833c18000120dce6000060f
noncomputable def c1971trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739939ebecd8e74e7afb3639c39ebecd8c64e7afb3731939ebecd8c60e7afb3731839ebecdce6007afb3631801ebecdcc6007afb301e001ebecdce60e7afb3
noncomputable def c1971trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252524173103) c1971trll c1971trlr
noncomputable def c1971trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x739801cd93d8e7007364f639c000d93d8c6007364f731801cd93d8c6000364f7318000d93c0038e7afc33c1939ebeee0c74e7afbb000f39ebf0dce6000364f
noncomputable def c1971trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d39cebac0784d796773c1839add9cf064e6b767002c39cebadcc64e7364f739939cd93d8e70e7364f731839cd93dce60e7364f631939cd93d8e74e7364f
noncomputable def c1971trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702432814671) c1971trrl c1971trrr
noncomputable def c1971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32294547379) c1971trl c1971trr
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2f3d9af339cc73980739cd639ac0018000), (unpackWindows 10 3 5 0xb00f0639d0638f0639cc7318c6300038000), c1971t⟩
theorem c1971tlll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlll.values = true := by
  decide +kernel
theorem c1971tllr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tllr.values = true := by
  decide +kernel
theorem c1971tll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704968272360) c1971tlll c1971tllr (by decide +kernel) c1971tlll_closed c1971tllr_closed
theorem c1971tlrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrl.values = true := by
  decide +kernel
theorem c1971tlrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlrr.values = true := by
  decide +kernel
theorem c1971tlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954678653) c1971tlrl c1971tlrr (by decide +kernel) c1971tlrl_closed c1971tlrr_closed
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254805875176) c1971tll c1971tlr (by decide +kernel) c1971tll_closed c1971tlr_closed
theorem c1971trll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trll.values = true := by
  decide +kernel
theorem c1971trlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trlr.values = true := by
  decide +kernel
theorem c1971trl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252524173103) c1971trll c1971trlr (by decide +kernel) c1971trll_closed c1971trlr_closed
theorem c1971trrl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrl.values = true := by
  decide +kernel
theorem c1971trrr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trrr.values = true := by
  decide +kernel
theorem c1971trr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702432814671) c1971trrl c1971trrr (by decide +kernel) c1971trrl_closed c1971trrr_closed
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32294547379) c1971trl c1971trr (by decide +kernel) c1971trl_closed c1971trr_closed
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 5826335277
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3033c0c00c0c30f0c00f1
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf3fcbff2c0c83f2cfc8033
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 5826335477
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd30f3c3c00c0c30f0c00f1
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf3fcbff2f0c83f2cfc8033
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 5832743217
noncomputable def c1974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f403dc0f4c3df0c40f100c0c3030c70f1
noncomputable def c1974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcce00cf00f033b0cecfc8ff2ffc8cce
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1974t⟩
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tl.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974tr.values = true := by
  decide +kernel
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 5835943217
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f00e3338ff20fcb3f2ffcbcce
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 5839143217
noncomputable def c1976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230f40fdc3f40f100c0c30f0c70f1
noncomputable def c1976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcce3fcbff23338033
noncomputable def c1976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1976tl c1976tr
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1976t⟩
theorem c1976tl_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tl.values = true := by
  decide +kernel
theorem c1976tr_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976tr.values = true := by
  decide +kernel
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1976tl c1976tr (by decide +kernel) c1976tl_closed c1976tr_closed
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 5851943217
noncomputable def c1977tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f7294af2007d9652bc83ff6594af2007d80b2bc8000000006020c4800018087f60016f20ffd80b2bc8
noncomputable def c1977tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ff79ccaf20ffdcb32bc801f79ccaf20ffd9732bc801f7994af20ffde652bc801f65ccaf2007dcb32bc8
noncomputable def c1977tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1098918472648) c1977tllll c1977tlllr
noncomputable def c1977tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xff57294b327fd59652cc93f57294b327fd580b2cc9ff560017324fd580b2cc93f56594b324f060003ea5833a0001637fd58000795eade0000a0407dca52bd001f7994af419d580002810000000ca04fd58005cc9
noncomputable def c1977tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33712057296) c1977tlll c1977tllr
noncomputable def c1977tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3f565ce7324fd5e659cc9ff579967324fd5ca59cc93f565967327fd59659cc9ff572967324fd580b9cc93f579ccb327fd5e732cc93f572ccb327fd5e652cc93f565ccb327fd59732cc9ff572ccb327fd580b9cc9
noncomputable def c1977tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fb2cc977407e97325dd3ffa5cc977407ee6525dd01fb2949774ffeca525dd3ffb994977407e96525dd01fa02c9774ffe80b25ddff579ce7324fd5cb39cc9ff572ce7324fd5e739cc987fa0015774ffe96525dd
noncomputable def c1977tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4386662358217) c1977tlrl c1977tlrr
noncomputable def c1977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088210414793) c1977tll c1977tlr
noncomputable def c1977trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf995fbb4003ca57eed01ff295fbb40039657eed01fb9cc9774ffee7325dd3c3e02dfbb407f9657eed
noncomputable def c1977trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87fa02ca4ba0ce800592e3ffa02ca4b80006652a1e00000194e080004a5438200012a50e080004a54a1e
noncomputable def c1977trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34332835565) c1977trlll c1977trllr
noncomputable def c1977trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ffb2ce64ba1fe973992e01fb2ce64b807e973992e3ffb99664ba1fee65992e3ffa5ce64ba1feca5992e01fb29664b8ffeca5992e3ffa59664b8ffe80b992e87fa02e64b807e965992e87fa59664b807ee65992e
noncomputable def c1977trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957845294) c1977trll c1977trlr
noncomputable def c1977trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9cca5d807fcb329763c3f2cca5d8f0f9732976000e5cca5d807f9732976000f2cca5d807f9652976000f2953f08f0600b297601e0594bec807ee73992e3ffb9ce64ba1fee73992eff5600164f8f0f9652976
noncomputable def c1977trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf295374c003e652dd301ff994b74c003ca52dd3000e594b74c07f9652dd301ff294b74c00380038173c18000120c078000060f000f994a9f8f0fe732976000f294a9f80784a52a7e01e1994a9f8f0f80b2dcb
noncomputable def c1977trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34333731190) c1977trrl c1977trrr
noncomputable def c1977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2336138434862) c1977trl c1977trr
noncomputable def c1977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1099187824093) c1977tl c1977tr
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x339ccb392e73996652c9659017329533994b322e65994a5291652016400140018000), (unpackWindows 11 3 5 0x787c07fc3fd3ffb067407e80f03c19feac0038000), c1977t⟩
theorem c1977tllll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllll.values = true := by
  decide +kernel
theorem c1977tlllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlllr.values = true := by
  decide +kernel
theorem c1977tlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1098918472648) c1977tllll c1977tlllr (by decide +kernel) c1977tllll_closed c1977tlllr_closed
theorem c1977tllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tllr.values = true := by
  decide +kernel
theorem c1977tll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33712057296) c1977tlll c1977tllr (by decide +kernel) c1977tlll_closed c1977tllr_closed
theorem c1977tlrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrl.values = true := by
  decide +kernel
theorem c1977tlrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlrr.values = true := by
  decide +kernel
theorem c1977tlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4386662358217) c1977tlrl c1977tlrr (by decide +kernel) c1977tlrl_closed c1977tlrr_closed
theorem c1977tl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088210414793) c1977tll c1977tlr (by decide +kernel) c1977tll_closed c1977tlr_closed
theorem c1977trlll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlll.values = true := by
  decide +kernel
theorem c1977trllr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trllr.values = true := by
  decide +kernel
theorem c1977trll_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34332835565) c1977trlll c1977trllr (by decide +kernel) c1977trlll_closed c1977trllr_closed
theorem c1977trlr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trlr.values = true := by
  decide +kernel
theorem c1977trl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957845294) c1977trll c1977trlr (by decide +kernel) c1977trll_closed c1977trlr_closed
theorem c1977trrl_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrl.values = true := by
  decide +kernel
theorem c1977trrr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trrr.values = true := by
  decide +kernel
theorem c1977trr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34333731190) c1977trrl c1977trrr (by decide +kernel) c1977trrl_closed c1977trrr_closed
theorem c1977tr_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2336138434862) c1977trl c1977trr (by decide +kernel) c1977trl_closed c1977trr_closed
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1099187824093) c1977tl c1977tr (by decide +kernel) c1977tl_closed c1977tr_closed
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 5864743217
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40f100c0c30f0c70f1
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfecfc8ff2ffcbcfe
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 5867943217
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 5871143217
noncomputable def c1980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f203c70f100c0c30f0c4c3d
noncomputable def c1980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c033ffc8cfef3fb033
noncomputable def c1980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1980tl c1980tr
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980tl_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tl.values = true := by
  decide +kernel
theorem c1980tr_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980tr.values = true := by
  decide +kernel
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1980tl c1980tr (by decide +kernel) c1980tl_closed c1980tr_closed
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 5880743217
noncomputable def c1981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03f70fd33f70f130f7c3100c0c3003c7c3d
noncomputable def c1981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f8033c03cff2ffc83f23ff7ffdcfc8cfe
noncomputable def c1981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1981tl c1981tr
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1981t⟩
theorem c1981tl_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tl.values = true := by
  decide +kernel
theorem c1981tr_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981tr.values = true := by
  decide +kernel
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1981tl c1981tr (by decide +kernel) c1981tl_closed c1981tr_closed
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 5883943217
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe3fc83f2cfcbff203f70f130f7c3100c0c3003c70fd
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03fffecff8ffe00cf0cf
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 5887143217
noncomputable def c1983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2c3f43f2cfcb0f130f7c3100c0c3003c40fd
noncomputable def c1983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00ff3f8033c03cccf
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1983t⟩
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tl.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983tr.values = true := by
  decide +kernel
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 5832751217
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33cbcf203c70f100c0c30c0c40fd
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c0333fcbff2303b033
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 1) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 5835951217
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf303bc0ecfc8ff2ffc8033
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 5839151217
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc8c0ec0cf3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 5848751217
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f70f100f7c3000c0c3003c703d
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fff2303b3f2f0c83f23fcbc0e
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 5851951217
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c803233f7cfdc0cb0f103f7c3000c0c3003c70fd
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3300ccc33c03f00e303bff2cfc8ff2003bc0e
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 1) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 5855151217
noncomputable def c1989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033ffc8c0e003f3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1989t⟩
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  decide +kernel
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 5861551217
noncomputable def c1990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40f100c0c30f0c30f1
noncomputable def c1990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333cc3ecfc8ff2ffcbc3e
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1990t⟩
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tl.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990tr.values = true := by
  decide +kernel
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 5864751217
noncomputable def c1991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203f70fd33f40f1c3c7c3000c0c30f0c7c3d
noncomputable def c1991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03fc3e33fbff2cfc8ff230fbcfe
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1991t⟩
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tl.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991tr.values = true := by
  decide +kernel
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 5867951217
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf30fbc3ecfc8ff2ffc8033
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 5871151217
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fc3e3fcbff230f8033
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 5880751217
noncomputable def c1994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf30f8ff2ffc80330fc80fdc3f40f100c0c30c3c73f2
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1994t⟩
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  decide +kernel
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 5883951217
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333f0feffc8c3e03f8033
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 5887151217
noncomputable def c1996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3f43f2cfcb0f100c0c3003c40fd
noncomputable def c1996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00f30f8033003c0cf
noncomputable def c1996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1996tl c1996tr
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1996t⟩
theorem c1996tl_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tl.values = true := by
  decide +kernel
theorem c1996tr_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996tr.values = true := by
  decide +kernel
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1996tl c1996tr (by decide +kernel) c1996tl_closed c1996tr_closed
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 5826359217
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f033ffc8033c03f3f2c3f43f2c3c403030c00f103f4ff2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1998M : Machine 4 := unpackMachine4 5832775217
noncomputable def c1998tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5f2dac872a0dab6b220a836adac8775cdab6b2000036adac801dcdab6b221d736adac872a001df2a1dd70077ca8875c01df2a20a4800018000000000601ca4800018001dc01df2a20a80077ca8
noncomputable def c1998tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e5b5db9ebbb56d76e550ed5b5db9000f56d76e7ae50003ba55414000ee94eeed5b5db9000196d4a040000003281000156d4a05ca85f2dac8775d7cb6b221d75f2dac882a17cb6b20ee50003ba5
noncomputable def c1998tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32043621064) c1998tlll c1998tllr
noncomputable def c1998tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15050ef9dc13b943be7707ae50ef9dc1eb9596d770550555b5dc13b9596d770550565b5dc13b9556d7707aee8ef9db9543a3be76e40038ef9db9ebbb96d76e550ee5b5db93bba3be76e7ae555b5dc1
noncomputable def c1998tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xda94e0800036bb91e54243be5bb4ee90ef96edeba43be5bb40000065382542596d5bb4ee965b56edeba596d5bb550955b56ed3ba556d5bb7ae955b56ed002596d5bb40090ef96ed
noncomputable def c1998tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2505791213) c1998tlrl c1998tlrr
noncomputable def c1998tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1026201181625) c1998tll c1998tlr
noncomputable def c1998trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a836bb976875cdaee5d9ca836bb97601dcdaee5d9ca85f3beaa82a17cefaa9dd736bb976775d7cefaaa0a836bbeaa01dd7cefaaa1d736bbeaa01dcdaefaa9dd736bbeaa72a0daefaaa1d75f3beaa
noncomputable def c1998trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x150555b58373b9556d60dfae555b5837000f56d5c5e0a8000050f000e000dc5c003e5b571701dc000143cee500004835414000120dca85f3b976775d7cee5da1d75f3b97682a17cee5d9ca8000050f
noncomputable def c1998trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32043678070) c1998trll c1998trlr
noncomputable def c1998trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20a85f2d557875d7cb555dca85f2d55701dd7cb555dca836ad55782a0dab555ddd75f2d557775cdab555d5050ef983701dcdab555cee50ef9837eb9596d60dd50565b5837eb943be60de1d736ad557
noncomputable def c1998trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xebba3be5dbd50e8ef976f543b96d5dbceeee5b576febbb96d5dbceee8ef976febbb56d5dbe0a800775673bbb56d5dbe1d700775675414000e17ddd7007756772a001dd59d50ed5b576f
noncomputable def c1998trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047201384543) c1998trrl c1998trrr
noncomputable def c1998tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023651043383) c1998trl c1998trr
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99858718) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1df201df2dad5b5be5adab40018000), (unpackWindows 13 3 5 0x2a1debba77760a83950875ceeb80772a0aeb9477280038000), c1998t⟩
theorem c1998tlll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlll.values = true := by
  decide +kernel
theorem c1998tllr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tllr.values = true := by
  decide +kernel
theorem c1998tll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32043621064) c1998tlll c1998tllr (by decide +kernel) c1998tlll_closed c1998tllr_closed
theorem c1998tlrl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlrl.values = true := by
  decide +kernel
theorem c1998tlrr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlrr.values = true := by
  decide +kernel
theorem c1998tlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2505791213) c1998tlrl c1998tlrr (by decide +kernel) c1998tlrl_closed c1998tlrr_closed
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1026201181625) c1998tll c1998tlr (by decide +kernel) c1998tll_closed c1998tlr_closed
theorem c1998trll_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trll.values = true := by
  decide +kernel
theorem c1998trlr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trlr.values = true := by
  decide +kernel
theorem c1998trl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32043678070) c1998trll c1998trlr (by decide +kernel) c1998trll_closed c1998trlr_closed
theorem c1998trrl_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trrl.values = true := by
  decide +kernel
theorem c1998trrr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trrr.values = true := by
  decide +kernel
theorem c1998trr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047201384543) c1998trrl c1998trrr (by decide +kernel) c1998trrl_closed c1998trrr_closed
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023651043383) c1998trl c1998trr (by decide +kernel) c1998trl_closed c1998trr_closed
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 2) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99858718) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5839175217
noncomputable def c1999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c1999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fcefffc80fcecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c1999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1999tll c1999tlr
noncomputable def c1999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333ff3bcfce0ff3b3fcefff3b000f
noncomputable def c1999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c1999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c1999trl c1999trr
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1999t⟩
theorem c1999tll_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tll.values = true := by
  decide +kernel
theorem c1999tlr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tlr.values = true := by
  decide +kernel
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1999tll c1999tlr (by decide +kernel) c1999tll_closed c1999tlr_closed
theorem c1999trl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trl.values = true := by
  decide +kernel
theorem c1999trr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999trr.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c1999trl c1999trr (by decide +kernel) c1999trl_closed c1999trr_closed
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 5855175217
noncomputable def c2000tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x328100000ccea32815314e00075ba8db14e00075ba8000091d6f99c000000be675180000ec00075ba800000000001803b1490000018053949000001803b14e00075ba8
noncomputable def c2000tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xec1d6f9daa5394c1d6f9daa0000000065382000009d465382000001d6f981e01d8a00eb7cb97298a00eb7cb9629ca00003aa500000adf33aa50000700eb7cb166d8a00eb7cb9
noncomputable def c2000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542707365) c2000tll c2000tlr
noncomputable def c2000trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x70000361700007ccea36175314e0000050fdb14e0000050f000ecbe67550f629ca0000048300000adf304835336c1d6f9daadb36c1d6f9daa01d8a00000483000ec0000050f
noncomputable def c2000trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x7299b00eb766766d9b00eb7667db36c0007555f629ca00eb766701d9b00eb76675394c0007555f3b36c0007555f7298a0000375766d8a0000375701d8aadf337575336c0007555f
noncomputable def c2000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1039373989549391) c2000trl c2000trr
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041701861825962) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1d6f900eb7be67500075adf33ccea30000300000), (unpackWindows 17 4 5 0x66d9b7299b01d9bdb14e5314e3b14edb36c5336c3b36c5394c000ec629ca66d8a7298a01d8a0000700000), c2000t⟩
theorem c2000tll_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tll.values = true := by
  decide +kernel
theorem c2000tlr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tlr.values = true := by
  decide +kernel
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542707365) c2000tll c2000tlr (by decide +kernel) c2000tll_closed c2000tlr_closed
theorem c2000trl_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000trl.values = true := by
  decide +kernel
theorem c2000trr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000trr.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1039373989549391) c2000trl c2000trr (by decide +kernel) c2000trl_closed c2000trr_closed
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 3) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041701861825962) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 5871175217
noncomputable def c2001tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c2001tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ffefffc80ffecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c2001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2001tll c2001tlr
noncomputable def c2001trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333fffbcffe0fffb3ffeffffb000f
noncomputable def c2001trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c2001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c2001trl c2001trr
noncomputable def c2001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2001tl c2001tr
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2001t⟩
theorem c2001tll_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tll.values = true := by
  decide +kernel
theorem c2001tlr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tlr.values = true := by
  decide +kernel
theorem c2001tl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2001tll c2001tlr (by decide +kernel) c2001tll_closed c2001tlr_closed
theorem c2001trl_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trl.values = true := by
  decide +kernel
theorem c2001trr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001trr.values = true := by
  decide +kernel
theorem c2001tr_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c2001trl c2001trr (by decide +kernel) c2001trl_closed c2001trr_closed
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 2) c2001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2001tl c2001tr (by decide +kernel) c2001tl_closed c2001tr_closed
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 5877575217
noncomputable def c2002tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbe6232819314e00075ba8db14e00075ba8000000000328100000adf3118000000000001803b149000001805394900000180000ec00075ba8
noncomputable def c2002tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62a4c1d6f9daa00000cc465382000001d6f989e66d8a00eb7cb9629ca00003aa50000700eb7cb15498a00eb7cb90000000065382
noncomputable def c2002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542707365) c2002tll c2002tlr
noncomputable def c2002trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7be623617db14e0000050f000ecadf3150f0000700003617000ec0000050fdb36c1d6f9daa01d8a00000483629ca000004839314e0000050f
noncomputable def c2002trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x66d9b00eb76673b15200eb76675499b00eb76679336c0007555f5498a0000375766d8a0000375762a4c0007555fdb36c0007555f
noncomputable def c2002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32479036545351) c2002trl c2002trr
noncomputable def c2002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2589814233734570) c2002tl c2002tr
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x1d6f900eb700075adf31be6230000300000), (unpackWindows 15 4 5 0x66d9b5499b3b152db14e9314edb36c9336c62a4c000ec629ca66d8a5498a01d8a0000700000), c2002t⟩
theorem c2002tll_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tll.values = true := by
  decide +kernel
theorem c2002tlr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tlr.values = true := by
  decide +kernel
theorem c2002tl_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542707365) c2002tll c2002tlr (by decide +kernel) c2002tll_closed c2002tlr_closed
theorem c2002trl_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002trl.values = true := by
  decide +kernel
theorem c2002trr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002trr.values = true := by
  decide +kernel
theorem c2002tr_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32479036545351) c2002trl c2002trr (by decide +kernel) c2002trl_closed c2002trr_closed
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 3) c2002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2589814233734570) c2002tl c2002tr (by decide +kernel) c2002tl_closed c2002tr_closed
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 5880775217
noncomputable def c2003tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5f312813b14000ea958a70075ba80000000ca04000473128101d801d6ea19260075ba8000000006018a48000180729200006019b60075ba8
noncomputable def c2003tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3df31cb13b257cc72c4ecdc731cb193371cc72c76cdc731cb13b251cc72c64c94731cb1db14000ea954e50003aa5000f1cc72c76c94731cb1
noncomputable def c2003tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526782962341) c2003tlll c2003tllr
noncomputable def c2003tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24cd8eb7cb1db363adf2c64c90eb7cb1db243adf2c4ecd8eb7cb1db377cc72c40038eb7cb1db257cc72c4ecddf31cb193377cc72c4ec90eb7cb1
noncomputable def c2003tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d998e772807656f9daa64995be76a99b656f9daa00019894e08000663989e93143adf2e76c50eb7cb900000194e0800056f989e
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014969892025) c2003tlrl c2003tlrr
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527956507825) c2003tll c2003tlr
noncomputable def c2003trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19b656f98ee3b14000120d9b666398ee01d95be63b992656f98ee66d95be772807666398ee66d998e772807656f9dca64995be772992666398ee
noncomputable def c2003trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64995be651d926663994766d998e651c07656f9947000f1cc585c003df3161701d8000143d8a7000050f000e000d85c0766639947
noncomputable def c2003trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435861255299) c2003trll c2003trlr
noncomputable def c2003trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36cdc7316673b257cc599f6c947316673b371cc599e4cdc73166766d801d557cec947316679314000dd5f6c50003757649801d557e4c94731667
noncomputable def c2003trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdb363add99f6c90eb76673b363add99e4cd8eb7667db377cc599cec90eb7667db257cc599cecddf3166793377cc599e4c90eb7667
noncomputable def c2003trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527956506215) c2003trrl c2003trrr
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1766933371207) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728294657482) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xadf398e475b8075be631cc40018000), (unpackWindows 16 3 5 0xdb37266cecded92932476498a7336c649803b14e56d8a931476280038000), c2003t⟩
theorem c2003tlll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlll.values = true := by
  decide +kernel
theorem c2003tllr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tllr.values = true := by
  decide +kernel
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526782962341) c2003tlll c2003tllr (by decide +kernel) c2003tlll_closed c2003tllr_closed
theorem c2003tlrl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlrl.values = true := by
  decide +kernel
theorem c2003tlrr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlrr.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014969892025) c2003tlrl c2003tlrr (by decide +kernel) c2003tlrl_closed c2003tlrr_closed
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527956507825) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trll_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trll.values = true := by
  decide +kernel
theorem c2003trlr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trlr.values = true := by
  decide +kernel
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435861255299) c2003trll c2003trlr (by decide +kernel) c2003trll_closed c2003trlr_closed
theorem c2003trrl_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trrl.values = true := by
  decide +kernel
theorem c2003trrr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trrr.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527956506215) c2003trrl c2003trrr (by decide +kernel) c2003trrl_closed c2003trrr_closed
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1766933371207) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 2) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728294657482) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 5883975217
noncomputable def c2004tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc73ff13ffc7cff1c3fc4cff10ffc700f1f0fc000f1c0fc000300c0c003f030fc00ff1
noncomputable def c2004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ffefffc80ffecffcbcff20ffc8fff2c3fcbc3f203fcb03f2c03f403f230fc8cff2
noncomputable def c2004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2004tll c2004tlr
noncomputable def c2004trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33fc0cf0c33f00cf3003c00cf3033c000f000cf00333fffbcffe0fffb3ffeffffb000f
noncomputable def c2004trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcff3f3f0fcf33f3c3fcffcf3f33cf3cf3fc3cfc0f3cc3cf0cf3c0fcf
noncomputable def c2004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 975) c2004trl c2004trr
noncomputable def c2004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c2004tl c2004tr
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2004t⟩
theorem c2004tll_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tll.values = true := by
  decide +kernel
theorem c2004tlr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tlr.values = true := by
  decide +kernel
theorem c2004tl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2004tll c2004tlr (by decide +kernel) c2004tll_closed c2004tlr_closed
theorem c2004trl_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trl.values = true := by
  decide +kernel
theorem c2004trr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004trr.values = true := by
  decide +kernel
theorem c2004tr_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 975) c2004trl c2004trr (by decide +kernel) c2004trl_closed c2004trr_closed
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 2) c2004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c2004tl c2004tr (by decide +kernel) c2004tl_closed c2004tr_closed
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 5826383217
noncomputable def c2005tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc700f1000c03030003c403f1
noncomputable def c2005tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2c03f403f2c0fcbc3f2
noncomputable def c2005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2005tll c2005tlr
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cff033c30cf0cf3cc00fc00cf000ffffc83ff2cffc8fff2000ccc0cf
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2005t⟩
theorem c2005tll_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tll.values = true := by
  decide +kernel
theorem c2005tlr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tlr.values = true := by
  decide +kernel
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2005tll c2005tlr (by decide +kernel) c2005tll_closed c2005tlr_closed
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 2) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 5826391217
noncomputable def c2006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccff2ffcb00f0fc80fdc3f40f100c0c30c3c73f2
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2006t⟩
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  decide +kernel
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 5826399237
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f103f70fd3333ccc00c0c30c0300f1
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 5826399337
noncomputable def c2008tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a7db6d6c8829f2b6db220a7b5ad6c8829e01b5b220a78dad6c8829fb6b5b200038e56dc0000ed95b7000006e56180000000006020a4800018000016dcac920a780036c8
noncomputable def c2008tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040004ac328101e036cadd007835b2b7401e1b6cadd0f0eedad9643c3b6db6590f0e8dad9643c3a000e590f0e806d9643c3ad6b65900780072b74
noncomputable def c2008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1286453588) c2008tll c2008tlr
noncomputable def c2008trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e0000143c0780e5650f00016194e08f05000048300016dd520cf056dadcbd3c156db72f4f050dadcbd3c14000f294f05006dcbd3c14d6b72f40000065382
noncomputable def c2008trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c15b6c9f6cf055b727db3c1401c9f6cf050db27db3c14d6c9f6c0780db9eab01e0d6e7aac003cac381701e1b95943c003800381701e001e7aac0786db9eab
noncomputable def c2008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32269231375) c2008trl c2008trr
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78494365) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4adbdcacd95872b5b72db64d6c86d90072b6dbb6b5ad68dad00db2b0c0018000), (unpackWindows 4 3 5 0x1e078280038000), c2008t⟩
theorem c2008tll_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tll.values = true := by
  decide +kernel
theorem c2008tlr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tlr.values = true := by
  decide +kernel
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1286453588) c2008tll c2008tlr (by decide +kernel) c2008tll_closed c2008tlr_closed
theorem c2008trl_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008trl.values = true := by
  decide +kernel
theorem c2008trr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008trr.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32269231375) c2008trl c2008trr (by decide +kernel) c2008trl_closed c2008trr_closed
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 2) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78494365) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 5826399457
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3d03f70fdf3f00f100c0c3033f30f1
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3c03cccf0fcf3f33fcbff200ccff3
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 5826399537
noncomputable def c2010tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x6298c00071afc7298c00071afc5319f000038dc0000700e35cb8000091c6b98cc01ddf000038dc3b94c00e35cb0000008d731aa46314c00e35cb03b949000001800000000000180631490000018000000ae635180eb94c00e35cb0
noncomputable def c2010tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7298c8d73beaa000ee8d73beaa000008d465382775ca1c6b9db100000000653826298c8d73beaa01dca1c6b9db101dca00003ba55318a1c6b9db1000001c6b999d000000000328100000cc6a32815318a00003ba5675ca1c6b9db1
noncomputable def c2010tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022202682108) c2010tll c2010tlr
noncomputable def c2010trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7298c00077fab000ee00077fab00007cc6a3717000eeae63550f00007000037176298c00077fab7298c0000050f000008d7334836298c0000050f5318a000004833bbae8d73beaaebbae8d73beaa01dca00000483000ee0000050f
noncomputable def c2010trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x675dd1c6b976f775dd1c6b976f5319d1c6b976f3bbae00e35567ebbae00e3556701ddd1c6b976f7298c00e35567775ca0007165701dca8d7316575318a00071657eb94c000036473b94c1c6b9647675ca00071657633ae00e35567
noncomputable def c2010tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1743052347553351) c2010trl c2010trr
noncomputable def c2010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1745674650762922) c2010tl c2010tr
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1c6b9ae63500e358d73100071cc6a30000300000), (unpackWindows 19 4 5 0x775dd675dd01ddd5319debbae3bbae633ae000ee7298c6298ceb94c3b94c6314c775ca675ca01dca5318a0000700000), c2010t⟩
theorem c2010tll_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tll.values = true := by
  decide +kernel
theorem c2010tlr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tlr.values = true := by
  decide +kernel
theorem c2010tl_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022202682108) c2010tll c2010tlr (by decide +kernel) c2010tll_closed c2010tlr_closed
theorem c2010trl_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010trl.values = true := by
  decide +kernel
theorem c2010trr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010trr.values = true := by
  decide +kernel
theorem c2010tr_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1743052347553351) c2010trl c2010trr (by decide +kernel) c2010trl_closed c2010trr_closed
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 3) c2010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1745674650762922) c2010tl c2010tr (by decide +kernel) c2010tl_closed c2010tr_closed
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 5893447237
noncomputable def c2011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c000c03c4ff2
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2011t⟩
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  decide +kernel
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 5893447257
noncomputable def c2012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f230c40f100c000c00c70f1
noncomputable def c2012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033ffc80cec33b033
noncomputable def c2012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2012tl c2012tr
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2012t⟩
theorem c2012tl_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tl.values = true := by
  decide +kernel
theorem c2012tr_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012tr.values = true := by
  decide +kernel
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2012tl c2012tr (by decide +kernel) c2012tl_closed c2012tr_closed
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 5893447277
noncomputable def c2013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f100c83f230c7c3100c000cc0300f1
noncomputable def c2013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf333bcceffc80cec338033
noncomputable def c2013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2013tl c2013tr
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2013t⟩
theorem c2013tl_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tl.values = true := by
  decide +kernel
theorem c2013tr_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013tr.values = true := by
  decide +kernel
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2013tl c2013tr (by decide +kernel) c2013tl_closed c2013tr_closed
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 5893447297
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c000c03c4ff2
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 5893447337
noncomputable def c2015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2f03c403f2c0fc800f1c03c4000c000c300300c0c4c0f1
noncomputable def c2015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33f00cec00cff3f2ccfc8f3f200338c00f
noncomputable def c2015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2015tl c2015tr
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2015t⟩
theorem c2015tl_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tl.values = true := by
  decide +kernel
theorem c2015tr_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015tr.values = true := by
  decide +kernel
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 2) c2015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2015tl c2015tr (by decide +kernel) c2015tl_closed c2015tr_closed
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 5893447357
noncomputable def c2016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8c3103c403100c000cc0c70f1
noncomputable def c2016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc3380333fcbff2033b033
noncomputable def c2016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2016tl c2016tr
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2016t⟩
theorem c2016tl_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tl.values = true := by
  decide +kernel
theorem c2016tr_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016tr.values = true := by
  decide +kernel
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2016tl c2016tr (by decide +kernel) c2016tl_closed c2016tr_closed
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 5893447377
noncomputable def c2017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f200cb03230cbc3103c700c00c000c30c70f1
noncomputable def c2017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33c03cccef3380ce3fcbff2c338033
noncomputable def c2017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2017tl c2017tr
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2017t⟩
theorem c2017tl_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tl.values = true := by
  decide +kernel
theorem c2017tr_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017tr.values = true := by
  decide +kernel
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2017tl c2017tr (by decide +kernel) c2017tl_closed c2017tr_closed
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 5893447397
noncomputable def c2018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c033033b0cec0ccff20fcb3f203c40300030c31c3c7ff2
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2018t⟩
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  decide +kernel
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 5893447457
noncomputable def c2019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c003c03c4ff2
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2019t⟩
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  decide +kernel
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 5893447477
noncomputable def c2020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f130c83f230c7c3100c003cc0f00f1
noncomputable def c2020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf333bcceffc80cec338033
noncomputable def c2020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2020tl c2020tr
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2020t⟩
theorem c2020tl_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tl.values = true := by
  decide +kernel
theorem c2020tr_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020tr.values = true := by
  decide +kernel
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2020tl c2020tr (by decide +kernel) c2020tl_closed c2020tr_closed
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 5893447497
noncomputable def c2021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c003cc0f00f1
noncomputable def c2021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cf00f333fcce033b0ce3338033
noncomputable def c2021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2021tl c2021tr
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2021t⟩
theorem c2021tl_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tl.values = true := by
  decide +kernel
theorem c2021tr_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021tr.values = true := by
  decide +kernel
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2021tl c2021tr (by decide +kernel) c2021tl_closed c2021tr_closed
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 5893447537
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f1003c700f100fc4003c000c000f0c03c03031
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2f0fc403f2c0fcbc3f2
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc03380033c00cffff20ffcb3ff23ffc800ce
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 2) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 5893447557
noncomputable def c2023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfcb0f10fc8c3100c003c03c4ff2
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2023t⟩
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  decide +kernel
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 5893447577
noncomputable def c2024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc80f100c003c30c70f1
noncomputable def c2024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033ffc80cec33b033
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2024t⟩
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  decide +kernel
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  decide +kernel
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 5896655217
noncomputable def c2025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc33bff20338033cfc800d0fc80f100c0c31c3c4ff2
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2025t⟩
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 1) c2025t.values = true := by
  decide +kernel
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
noncomputable def c2026M : Machine 4 := unpackMachine4 5896695217
noncomputable def c2026tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f20003403f2c0fcb00f1303c43031000c30030003c7c0f1
noncomputable def c2026tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c30cfcc33f00cec00cff3f2ccfc8f3f200338c00f
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2026t⟩
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  decide +kernel
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  decide +kernel
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 5896775217
noncomputable def c2027tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1c03c403f1c0fc43031000c000f0c03c000f1
noncomputable def c2027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc80ff2c3fc8c3f2000f403f2c0fcbc3f2
noncomputable def c2027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c2027tll c2027tlr
noncomputable def c2027trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fc03380033c00cffff20ffcb3ff23ffc800ce
noncomputable def c2027trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c2027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2027trl c2027trr
noncomputable def c2027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c2027tl c2027tr
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2027t⟩
theorem c2027tll_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tll.values = true := by
  decide +kernel
theorem c2027tlr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tlr.values = true := by
  decide +kernel
theorem c2027tl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c2027tll c2027tlr (by decide +kernel) c2027tll_closed c2027tlr_closed
theorem c2027trl_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trl.values = true := by
  decide +kernel
theorem c2027trr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027trr.values = true := by
  decide +kernel
theorem c2027tr_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2027trl c2027trr (by decide +kernel) c2027trl_closed c2027trr_closed
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 2) c2027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c2027tl c2027tr (by decide +kernel) c2027tl_closed c2027tr_closed
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 5899847217
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c31f0c4032
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf333bccec0380cec338033
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 5903047217
noncomputable def c2029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf00cc0cec33800f3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  decide +kernel
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2030M : Machine 4 := unpackMachine4 5909463217
noncomputable def c2030tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154103208e5613789d031d8239584d6001d03208e5613781d031d8239584d60c7954000058234040c7550001608d01040c7608e56135874e5500001608d01040c7608e5613389d031d8239584ce00007400005823300000000000000c0000000208e5603001d031d8239584ce1d59540000582340
noncomputable def c2030tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154274239584e5317954108e561394c401e74239584e5313954108e561394c5040c74000000e150001d08e561394c565504239584e5310000000000031405d5502400000050140c74e0000001404740c2400000050142740c8239584de279d03208e561378550409000000140400000239580c501
noncomputable def c2030tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 548598167970911096) c2030tlll c2030tllr
noncomputable def c2030tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x154103239584de7540c78a1608e56d8401d03239584de7541031d0058235956740c7a08e560a4d1d031d0058235956740c7401608d6551d031e8239582934c7565401608e54140c795005823950400001c01608e5414279d08e561394c679e74239584e53131d3950058239505040c7a08e560a4d
noncomputable def c2030tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x39541000000580996550400000160260000001608e560780000000003147020000009580c51c0801d0300000160261d031d0058233a55031d38000580a8d40c7560001602a34c74e28000015b8142740c8e561379d679d03239584de7531d58a0000056e06740c7401608ce95
noncomputable def c2030tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 548598180976320117) c2030tlrl c2030tlrr
noncomputable def c2030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 549003900766971185) c2030tll c2030tlr
noncomputable def c2030trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xe5509e56139674231e5509584e59d0800079e56139674274e5509584e59d0a740c7400001553a0000079584e59d09d595425613967421d031d00000554e9040c7a08e56d52a9d031e82395b54a9031d5800056d52a31d5500000058099031d3800056d52a1d031e82395b54a9040c7400001553a
noncomputable def c2030trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc75540000000903395410000000240d6550400000009039d031e1608e56158740c7858239585641031e1608e5615801d03000000090340c74e1608e5615909e79e5613967429e79e79584e59d0954279e5613967427954279584e59d0801e79e5613967421e79e79584e59d09031d58582395856
noncomputable def c2030trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1609203322638133058) c2030trll c2030trlr
noncomputable def c2030trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x279d030582395d631e740c1608e5758d09d030582395d639e79d0823958313c79e74208e560c4f4279d0823958313c01d030582395d630079d0823958313c00001c00000d0170000078e5603405dd595400000010170001d0823958303dd3954000000101740c755000000405d54274208e560c4f
noncomputable def c2030trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x9e79e78e5613425cc7954001608d0971e79e78e5613425c01e79e39584d0975509e78e5613425d09e79e39584d0975954278e5613425c00079e39584d0973954278e5613425d541030000015d8331d59500000541bd031e5458239506f795410000160323de5509e39584d097
noncomputable def c2030trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 897594288794325103) c2030trrl c2030trrr
noncomputable def c2030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127543348825103) c2030trl c2030trr
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2185657592204845094) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x1608e50058230001608239588e56130000058e5603000003000000), (unpackWindows 41 4 6 0x9e79e74279e71e79e75509e70079e77954275954273954270001e79d031e41031e1d031e9d031d41031d1d031d40c75640c79540c75531d59531d3959e79d04279d01e79d05509d00079d031e55031d55075655074e5507954105954103954100001d040c74e9e740c42740c1e740c55040c00740c000007000000), c2030t⟩
theorem c2030tlll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlll.values = true := by
  decide +kernel
theorem c2030tllr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tllr.values = true := by
  decide +kernel
theorem c2030tll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 548598167970911096) c2030tlll c2030tllr (by decide +kernel) c2030tlll_closed c2030tllr_closed
theorem c2030tlrl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlrl.values = true := by
  decide +kernel
theorem c2030tlrr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlrr.values = true := by
  decide +kernel
theorem c2030tlr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 548598180976320117) c2030tlrl c2030tlrr (by decide +kernel) c2030tlrl_closed c2030tlrr_closed
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 549003900766971185) c2030tll c2030tlr (by decide +kernel) c2030tll_closed c2030tlr_closed
theorem c2030trll_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trll.values = true := by
  decide +kernel
theorem c2030trlr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trlr.values = true := by
  decide +kernel
theorem c2030trl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1609203322638133058) c2030trll c2030trlr (by decide +kernel) c2030trll_closed c2030trlr_closed
theorem c2030trrl_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trrl.values = true := by
  decide +kernel
theorem c2030trrr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trrr.values = true := by
  decide +kernel
theorem c2030trr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 897594288794325103) c2030trrl c2030trrr (by decide +kernel) c2030trrl_closed c2030trrr_closed
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127543348825103) c2030trl c2030trr (by decide +kernel) c2030trl_closed c2030trr_closed
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 3) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2185657592204845094) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 5909479217
noncomputable def c2031tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab120000a06caa80b88b072920000a058aa80b88b0000000006000006fb218001dc02e36a1caa80b88b0
noncomputable def c2031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72aa5c6d9d4ee51711b5555945c46d54003971beb90001d90ca058aa8000615b2aa0001856ac51711b55
noncomputable def c2031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2031tll c2031tlr
noncomputable def c2031trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ddbec943d556000048301dc000143d5560005c2600012194e08000637d91e3b940017098ee50000483
noncomputable def c2031trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x555802e15beac50005ae355940016b8ecab00b8547000fd90dc5d8ab00b854772ac02e151cee5637dacb
noncomputable def c2031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2031trl c2031trr
noncomputable def c2031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2031tl c2031tr
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc6fa5c6c05c6fb2000bd90c0018000), (unpackWindows 13 3 5 0x595672acc55acaab95562aa03b95562aca3b9556280038000), c2031t⟩
theorem c2031tll_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tll.values = true := by
  decide +kernel
theorem c2031tlr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tlr.values = true := by
  decide +kernel
theorem c2031tl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2031tll c2031tlr (by decide +kernel) c2031tll_closed c2031tlr_closed
theorem c2031trl_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trl.values = true := by
  decide +kernel
theorem c2031trr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031trr.values = true := by
  decide +kernel
theorem c2031tr_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2031trl c2031trr (by decide +kernel) c2031trl_closed c2031trr_closed
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 2) c2031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2031tl c2031tr (by decide +kernel) c2031tl_closed c2031tr_closed
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 5909503217
noncomputable def c2032tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d070e7233100001e856587400004de8561d000021596140400000000c501000023603140400007a1585010079614de850001e57137a1400001e14de85000000863603000000000000c0000007236030000740015e84c1030900000501
noncomputable def c2032tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1031b78a70e8d1d055c4de2a14741585378a851d031e84e71b474154de853591d030a70e71b4741500578a8500741378a7154000715e8634100740578a715654154de8533995055e29c4ce6541515e853390001de29c8d04741515e85359
noncomputable def c2032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1995094565681) c2032tll c2032tlr
noncomputable def c2032trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d000000c0f1e541e8537958740c000009031e540a7137958740c00015e260001ce723950801d07a14de5600000a72360780000596147020000215851c0800000031470240c6d37a13a3400074de856950000180c51c0800007a18d81e
noncomputable def c2032trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x795c39c423c01e584e7108f1e540a70e55cc740c29c8db631d031e8636d8c79507a1395730074057a1556c00077a15901700741e856556c00078d80d0170074218d8303c00070000d0170001e1596405c01d04de8555b
noncomputable def c2032tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1994780969999) c2032trl c2032trr
noncomputable def c2032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284889843256973) c2032tl c2032tr
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x7a18ca7234de8457a185379c4de0057a139c70e71e29c86361c8d87a15a15967a14ca7137a138a70e4de28578a0001636030000c0000), (unpackWindows 6 3 6 0x794795000740740c0001c0000), c2032t⟩
theorem c2032tll_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tll.values = true := by
  decide +kernel
theorem c2032tlr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tlr.values = true := by
  decide +kernel
theorem c2032tl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1995094565681) c2032tll c2032tlr (by decide +kernel) c2032tll_closed c2032tlr_closed
theorem c2032trl_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trl.values = true := by
  decide +kernel
theorem c2032trr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032trr.values = true := by
  decide +kernel
theorem c2032tr_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1994780969999) c2032trl c2032trr (by decide +kernel) c2032trl_closed c2032trr_closed
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 2) c2032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284889843256973) c2032tl c2032tr (by decide +kernel) c2032tl_closed c2032tr_closed
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 5909511217
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca9969766572a6ca5d9940006603281000e5a5f2e4003b297cb901dd7652ea1ca48000281000000006000005f3018001dc02d2ea00000003281
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b954be670c0775f3050f000e000dc5c003e6037173b954bb2938ee5000048300010194e0800052f981e3b940016898077000050f
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14be594b9697bb2802d2f9852ec000b980c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 2) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 5909519217
noncomputable def c2034tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xc50140c7130000001404c71c4c0000005018d031c0055da7dc2340c70000569f701d031c0055da7dc0740c240000005018e340c00015a7dc078d030000569f7042340c00015a7dc0000740000569f300000000000000c00000001a7e15030000740c00015a7dc0740c70000569f70
noncomputable def c2034tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x740c00569f85c478d030015a7e1718d0319000005397638e340015a7e13100000700569f8504c71c4c0000157691e38d000569f84c4742340015a7e1318d08d000569f84c4000740015a7e13140c7130000003856340c64000000e150078d000569f84c508e340015a7e131
noncomputable def c2034tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 135379600641) c2034tlll c2034tllr
noncomputable def c2034tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x78d015a7e18cc8742340569f8633200740c000005689800000215031470200000015a7e15078000740569f863321d031900569f3a1638d03055da7e17140c71300015a29f478d03055da7e1718e340c00569f85c401d03055da7e17142340c15769f85c4000000000314702
noncomputable def c2034tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x742315a7e18d0878d08c569f8634200000715a7e18d0908e341769f863328e38d05da7e18cc800078c569f863428d08d05da7e18cc801e341769f863321d08d05da7e18cca38e340569f863321e38d015a7e18cc908e340569f863320001d05da7e18cc878e341769f86332
noncomputable def c2034tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2540650337647747890) c2034tlrl c2034tlrr
noncomputable def c2034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192612775221256561) c2034tll c2034tlr
noncomputable def c2034trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c00000d0170001d0000000303c000741a7e150c0f40c71c000157693a340c70000015a4e40c71c000005693801d0300000009038e38e315a7e18d0878e38c569f863424238e315a7e18d0874238c569f863428e342315a7e18d0801e38c569f863428d08e315a7e18d08740c70000015a4e
noncomputable def c2034trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x8e340c00000e719c78d030000539c671e340c00000e719e340c70000039c4f00740c15a7e1654d08d030000039c678d031c00568a713c740c70015a7d33b1d031c00568a713d031c7000000133b40c71c00015a4cae340c7000000133b8d031c0000054cec740c70000039c4f
noncomputable def c2034trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2059524952087) c2034trll c2034trlr
noncomputable def c2034trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1d08d00055da31fe342340015768c7f4238d000015a31fe342340000568c7f1e38d000015a31fe38e340000568c7f0078d000015a31fe38d03000001596b42340c00015765ac78d03000001596b8e340c00014e719c01d030569f39c6742340c00000565ac742340000568c7f
noncomputable def c2034trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x42342315769f421e38d08c55da7d08700742315769f421d08e38c015a7d0878e38e300569f421c78d08c55da7d0878d08e300569f421c01e38c015a7d0871d08e300569f421d08d08c015a7d08700742300569f421c78d08c015a7d0878e342300569f421c78e38c015a7d087
noncomputable def c2034trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 132766392373383) c2034trrl c2034trrr
noncomputable def c2034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192612774863412327) c2034trl c2034trr
noncomputable def c2034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1192619120302515010) c2034tl c2034tr
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x15a7e115769f00569f0055da00015a00015769f8540000057e1503000003000000), (unpackWindows 27 4 6 0x8e38e34238e31e38e38d08e31d08e30078e38e34234234231e34230074230001e340c71c8d031c1d031c8e38d04238d01e38d08d08d01d08d00078d00001d08e340c42340c1e340c00740c000007000000), c2034t⟩
theorem c2034tlll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlll.values = true := by
  decide +kernel
theorem c2034tllr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tllr.values = true := by
  decide +kernel
theorem c2034tll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 135379600641) c2034tlll c2034tllr (by decide +kernel) c2034tlll_closed c2034tllr_closed
theorem c2034tlrl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlrl.values = true := by
  decide +kernel
theorem c2034tlrr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlrr.values = true := by
  decide +kernel
theorem c2034tlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540650337647747890) c2034tlrl c2034tlrr (by decide +kernel) c2034tlrl_closed c2034tlrr_closed
theorem c2034tl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192612775221256561) c2034tll c2034tlr (by decide +kernel) c2034tll_closed c2034tlr_closed
theorem c2034trll_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trll.values = true := by
  decide +kernel
theorem c2034trlr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trlr.values = true := by
  decide +kernel
theorem c2034trl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2059524952087) c2034trll c2034trlr (by decide +kernel) c2034trll_closed c2034trlr_closed
theorem c2034trrl_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trrl.values = true := by
  decide +kernel
theorem c2034trrr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trrr.values = true := by
  decide +kernel
theorem c2034trr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 132766392373383) c2034trrl c2034trrr (by decide +kernel) c2034trrl_closed c2034trrr_closed
theorem c2034tr_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192612774863412327) c2034trl c2034trr (by decide +kernel) c2034trl_closed c2034trr_closed
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 3) c2034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1192619120302515010) c2034tl c2034tr (by decide +kernel) c2034tl_closed c2034tr_closed
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2035M : Machine 4 := unpackMachine4 5909583217
noncomputable def c2035tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3281ffdd0000b8dc03b9490000028174209000002813fdd0000b8dc0000000000018000000c6fb2180000ee000b8da887dd0000b8dc0
noncomputable def c2035tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1fee0171bec1fba10001b7ea9000eec6db7ea9000070171beb987fee001b7ea9fb9550000069584155000006953ffee001b7ea9fffee001b7ea9
noncomputable def c2035tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3747885697) c2035tlll c2035tllr
noncomputable def c2035tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xec86538201dca2e36dbd53b9550171b6f50000000065382ffdca0000dbd53ffee0171bec187fee0171bec1fffee0171bec17420a0000dbd5
noncomputable def c2035tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7db6fdfba87fff036fdfbafffff036fdfba743ff036fdfba01dca00005c26fba1000005c2601fff036fdfba3ffff036fdfba
noncomputable def c2035tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 775411998) c2035tlrl c2035tlrr
noncomputable def c2035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2045014342483649) c2035tll c2035tlr
noncomputable def c2035trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xffdd0036fdfc2fffff2e37dfba3fdd0036fdfc287dd0036fdfc23ffff2e37dfbafba1f2e37dfba01fff2e37dfba743ff2e37dfba87fff2e37dfba
noncomputable def c2035trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1dca2e37dacb87dd000000837ffdd0000008373fdd00171b8370000700003717fba1000000483000ee0000050f000eec6fb250f00007df643717
noncomputable def c2035trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32753420600451) c2035trll c2035trlr
noncomputable def c2035trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xfba1f001b777787fee000b856ffffee000b856ffba10000b856f7420a00005ae3fffee0000d85f01fee2e36d85fffdca00005ae33ffee000b856f
noncomputable def c2035trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfffff0171b7773ffff0171b77787fff0171b77701fff0171b77787fff001b7777fffff001b7777000ffc6db7777743ff0171b777
noncomputable def c2035trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1125895613675383) c2035trrl c2035trrr
noncomputable def c2035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2045014318307423) c2035trl c2035trr
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1095992074170) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x2e37d0171b000b8c6db7001b7c6fb22e36d0000d00005df6430000300000), (unpackWindows 22 4 5 0xfffff87fff3ffff743ff01ffffba1f000fffba10ffdd087dd03fdd0fffee87fee3ffee743ee01fee000ee7420affdca01dca0000700000), c2035t⟩
theorem c2035tlll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlll.values = true := by
  decide +kernel
theorem c2035tllr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tllr.values = true := by
  decide +kernel
theorem c2035tll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3747885697) c2035tlll c2035tllr (by decide +kernel) c2035tlll_closed c2035tllr_closed
theorem c2035tlrl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlrl.values = true := by
  decide +kernel
theorem c2035tlrr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlrr.values = true := by
  decide +kernel
theorem c2035tlr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 775411998) c2035tlrl c2035tlrr (by decide +kernel) c2035tlrl_closed c2035tlrr_closed
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2045014342483649) c2035tll c2035tlr (by decide +kernel) c2035tll_closed c2035tlr_closed
theorem c2035trll_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trll.values = true := by
  decide +kernel
theorem c2035trlr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trlr.values = true := by
  decide +kernel
theorem c2035trl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32753420600451) c2035trll c2035trlr (by decide +kernel) c2035trll_closed c2035trlr_closed
theorem c2035trrl_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trrl.values = true := by
  decide +kernel
theorem c2035trrr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trrr.values = true := by
  decide +kernel
theorem c2035trr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1125895613675383) c2035trrl c2035trrr (by decide +kernel) c2035trrl_closed c2035trrr_closed
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2045014318307423) c2035trl c2035trr (by decide +kernel) c2035trl_closed c2035trr_closed
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 3) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1095992074170) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 5909591217
noncomputable def c2036tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ca996976e572a6da5db940006603281000e5a5f2e4003b697cb901dd76d2ea1ca48000281000000006000005f3018001dc02d2ea00000003281
noncomputable def c2036tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b954be670c0775f3050f000e000dc5c003e6037173b954bb6938ee5000048300010194e0800052f981e3b940016898077000050f
noncomputable def c2036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2036tl c2036tr
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14be5b4b9697bb6802d2f9852ed000b980c0018000), (unpackWindows 4 3 5 0x1dc77280038000), c2036t⟩
theorem c2036tl_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tl.values = true := by
  decide +kernel
theorem c2036tr_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036tr.values = true := by
  decide +kernel
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 2) c2036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2036tl c2036tr (by decide +kernel) c2036tl_closed c2036tr_closed
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 5909599217
noncomputable def c2037tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x7016dbeb901dca016dbee1fb95500000695000000000328100000df643281c4155000006953b94900000281fb958000b6dc0c4158000b6dc0000ee000b6da8000000000018000000b6fb21803b958000b6dc05620900000281
noncomputable def c2037tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xfbbee2db7dfaac43ee2db7dfaa000ee2db7dfaa72b1000005b2682b1000005b263bbee2db7dfaa00000ec865382000002db7d91e3b955016db6f587dca016dbee15620a016dbee1000000006538201dca00005b26
noncomputable def c2037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2108631397809889) c2037tll c2037tlr
noncomputable def c2037trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x1dca2db7dacb77dca0000dc57c41580000083700007df643717fb958000008373b958016db837000ee0000050f000eeb6fb250f72b100000048382b102db7dfaa01dca0000048382b10000004830000700003717
noncomputable def c2037trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x87ddf016db7775621f016db77701ddf016db777c43ee000b656f72b10000b656f77ddf016db7775620a00005adb3bbee000b656f77dca00005adb5620a0000dc5701dca2db6dc5787dca00005adbfbbee000b656f
noncomputable def c2037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2390106350607447) c2037trl c2037trr
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2017673323470762) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2db7d016db000b6b6fb200005df6430000300000), (unpackWindows 19 4 5 0x5621f87ddf77ddf01ddfc4158fb9583b95882b1072b10c43eefbbee3bbee000ee5620a87dca77dca01dca0000700000), c2037t⟩
theorem c2037tll_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tll.values = true := by
  decide +kernel
theorem c2037tlr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tlr.values = true := by
  decide +kernel
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2108631397809889) c2037tll c2037tlr (by decide +kernel) c2037tll_closed c2037tlr_closed
theorem c2037trl_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037trl.values = true := by
  decide +kernel
theorem c2037trr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037trr.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2390106350607447) c2037trl c2037trr (by decide +kernel) c2037trl_closed c2037trr_closed
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 3) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2017673323470762) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 5915855217
noncomputable def c2038tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3eee01c6b8407bc6b8ac901ef5ae2b2407be2b8ac90000000ca05dbb800061500000000603776000018072920000a05dbb80038b1
noncomputable def c2038tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56b891e00018948e08000571238200015c4a47807bd715ae101ef1ad6b8407bd6b5ae101ef8ad6b840000065382
noncomputable def c2038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33166678753) c2038tll c2038tlr
noncomputable def c2038trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dc38e25b8003d6b5c5e000f8ad7178003d715c5e3bb601c717807d8e35c5e3b94001709807700b8daa000f1c4b6e8003c6b5c5e
noncomputable def c2038trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeed8005be3000f1ae2f2c003d6b8bcb000f8ae2f2c003d712bcb3b94000120c077000050f000e000dc5c07d8e38bcb
noncomputable def c2038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013680494) c2038trl c2038trr
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103516446) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c56b88d7038e2b8ae2b5ad6b1ad471ad71200e200140018000), (unpackWindows 7 3 5 0x776c07dbb7701dc77280038000), c2038t⟩
theorem c2038tll_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tll.values = true := by
  decide +kernel
theorem c2038tlr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tlr.values = true := by
  decide +kernel
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33166678753) c2038tll c2038tlr (by decide +kernel) c2038tll_closed c2038tlr_closed
theorem c2038trl_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trl.values = true := by
  decide +kernel
theorem c2038trr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038trr.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013680494) c2038trl c2038trr (by decide +kernel) c2038trl_closed c2038trr_closed
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 2) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103516446) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 5925447237
noncomputable def c2039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f203c70f133c4cccf33300c00c30303030c31
noncomputable def c2039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffff8033c03c3fecff80fe3fcbff2c3f8ffe
noncomputable def c2039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2039tl c2039tr
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039tl_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tl.values = true := by
  decide +kernel
theorem c2039tr_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039tr.values = true := by
  decide +kernel
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2039tl c2039tr (by decide +kernel) c2039tl_closed c2039tr_closed
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 5925447257
noncomputable def c2040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f230c40f100c0c0cc0c70f1
noncomputable def c2040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333c033ffc80fec3fb033
noncomputable def c2040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2040tl c2040tr
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2040t⟩
theorem c2040tl_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tl.values = true := by
  decide +kernel
theorem c2040tr_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040tr.values = true := by
  decide +kernel
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2040tl c2040tr (by decide +kernel) c2040tl_closed c2040tr_closed
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 5925447277
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1c0c83f230c7c3100c0c0cf0300f1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccf33fbcfeffc80fec3f8033
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 5925447297
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c03303fb0fec0ccff20fcb3f203c40303030c31c3c7ff2
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 5925447337
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24a780006c10000000ca0400042c3281002b0b6e1d0f250010b643c956dc2d924a4800028192b30b6e0d00796e16da892b200020d24ac8000814000000006000006e1618001e4085b6a00005b70b54
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf255b707db000f0b0e45cf2500107db01e5b85943c079000050f01e4085943c00380039173c956db72f8f250005ca63c9400372f80005865382000f0b6fb24000006538200016df6a78f250000483
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518934206145) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x85b7b85810b5b7000210b0c0018000), (unpackWindows 4 3 5 0x1e479280038000), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518934206145) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 5925447397
noncomputable def c2044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c03303fb0fe003cff20fcb3f203c40303030c31c3c7ff2
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  decide +kernel
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 5925447457
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8c3100c0c3cf0f3c31
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333ccfeffc80fec3fbcfe
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 1) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 5925447477
noncomputable def c2046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcb0f1f0c83f230c7c3100c0c3cf0f00f1
noncomputable def c2046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf33fbcfeffc80fec3f8033
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2046t⟩
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tl.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046tr.values = true := by
  decide +kernel
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 5925447497
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f230c7c3100c0c3cf0f00f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fcfe03fb0fe33f8033
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 1) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 5925447537
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x1303eb97ec3c149000002816298c0000fadc000007d72facc01e0a0000fadc8298c0000fadc3c14c001f5cb0000f0001f5ca86314c001f5cb03c15700000794000000000018000000ae5f51805319700000794ec14c001f5cb0
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6298c00005ba68298c00005ba6000007d73b99e0000000065382000007d46538201e0a00005ba66760a03eb9db18760a03eb9db15318a03eb9db1000000000328100000cbea328101e0a03eb9db10000703eb9dc1
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1461839363834497) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7cbea38176314c0000063f000f0ae5f550f8298c00000483000f00000050f0000700003817ec3b07d73beaa01e0a00000483633b07d73beaa8298c7d73beaa000f07d73beaa3c3b07d73beaa6298c00000483
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6761d03eb986f8761d03eb986f5319d03eb986f3c3b0001f5567ec3b0001f556701e1d03eb986f01e0a7d72f6578298c001f55676760a0000f6573c14c03eb963f5318a0000f6578760a0000f657633b0001f5567
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4153181835626047) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1734533237161642) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x3eb9ae5f5001f57d72f0000fcbea30000300000), (unpackWindows 19 4 5 0x8761d6761d01e1d5319dec3b03c3b0633b0000f08298c6298cec14c3c14c6314c8760a6760a01e0a5318a0000700000), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1461839363834497) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4153181835626047) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 3) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1734533237161642) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 5925447577
noncomputable def c2049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfc3fbff203f8033cfcb0f10fc8c3100c0c3c03c4ff2
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2049t⟩
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  decide +kernel
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 5925447597
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc80f100c0c3c30c70f1
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f00fc3f8033003c0cf
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 5931847217
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff203c70f100c0c31f0c7c32
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33c03cccf33fbcfef0f80fec3f8033
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 5935047217
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f033c3f8033c03fff2cfc8ff2c3c403030c40f10fc80fe
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 5941447217
noncomputable def c2053tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xadde32813b14900000281541890000028100000000032813b150000b3ab083150000b3ab00000000000180000009d6ef180000ec000b3aa8cb150000b3ab0
noncomputable def c2053tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x62a0c2ceb7caa01d8a000059a662a0c000059a6000ec2ceb7caa000000006538200000bbc6538201d8a01675bc15418a01675bc16658a01675bc1000002ceb779e
noncomputable def c2053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30088321969) c2053tll c2053tlr
noncomputable def c2053trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7adde36178315000000617cb15000000617000070000361762a0c00000483000ec0000050f8332c2ceb7caacb32c2ceb7caa01d8a00000483000ec9d6ef50f
noncomputable def c2053trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x665990167565f3b1500167565f01d990167565f541990167565f3b32c000b35578332c000b35575418a0000584f6658a0000584f62a0c000b3557cb32c000b3557
noncomputable def c2053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32479296321599) c2053trl c2053trr
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1041427243695274) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2ceb701675000b39d6ef00005adde30000300000), (unpackWindows 16 4 5 0x665995419901d99cb150831503b150cb32c8332c3b32c62a0c000ec6658a5418a01d8a0000700000), c2053t⟩
theorem c2053tll_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tll.values = true := by
  decide +kernel
theorem c2053tlr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tlr.values = true := by
  decide +kernel
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30088321969) c2053tll c2053tlr (by decide +kernel) c2053tll_closed c2053tlr_closed
theorem c2053trl_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053trl.values = true := by
  decide +kernel
theorem c2053trr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053trr.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32479296321599) c2053trl c2053trr (by decide +kernel) c2053trl_closed c2053trr_closed
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 3) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041427243695274) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 5944647217
noncomputable def c2054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc703f130fc700f1000c03031003c403f1
noncomputable def c2054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8cff2f3fc80ff2c0fc8c3f2f0fcb0ff2
noncomputable def c2054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2054tll c2054tlr
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3f33cf3cf3f30cff033c30cf0cf3cc00fc00cf000fc03f8fff2fffc800fe000ccc0cf
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2054t⟩
theorem c2054tll_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tll.values = true := by
  decide +kernel
theorem c2054tlr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tlr.values = true := by
  decide +kernel
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2054tll c2054tlr (by decide +kernel) c2054tll_closed c2054tlr_closed
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 2) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 5947847217
noncomputable def c2055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cc0fec3fb00f3fc83f2cfc80f100c0c31c3c7ff2
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  decide +kernel
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 5954247217
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cfff200cf00fcfcbc320fcb0f100c00f130c8ff2
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 6149447237
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbff10fcb3f1c3c43f13fc73ccc3303cc003003003c30f003300f1
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f00cc00f3f3bff20f3b3ceff380cf
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 6149447277
noncomputable def c2058tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3303cccf3000c00c00f0c3c00cc
noncomputable def c2058tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcbff10fc73f13fc4032
noncomputable def c2058tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2058tll c2058tlr
noncomputable def c2058trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3803330cf3ce00380ce0f38fce
noncomputable def c2058trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2058tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2058trl c2058trr
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2058t⟩
theorem c2058tll_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tll.values = true := by
  decide +kernel
theorem c2058tlr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tlr.values = true := by
  decide +kernel
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2058tll c2058tlr (by decide +kernel) c2058tll_closed c2058tlr_closed
theorem c2058trl_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trl.values = true := by
  decide +kernel
theorem c2058trr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058trr.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2058trl c2058trr (by decide +kernel) c2058trl_closed c2058trr_closed
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 6149447297
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10f333cc033003003c30f0c3330f1
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 6149447337
noncomputable def c2060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f103f3000f1033c4cff0000c00f30303c003cc
noncomputable def c2060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03f300fc80fcec00cf0ff3
noncomputable def c2060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2060tl c2060tr
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2060t⟩
theorem c2060tl_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tl.values = true := by
  decide +kernel
theorem c2060tr_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060tr.values = true := by
  decide +kernel
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2060tl c2060tr (by decide +kernel) c2060tl_closed c2060tr_closed
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 6149447377
noncomputable def c2061tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f333f003330f000c00f00fc30cc
noncomputable def c2061tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8f32fcc83f2ffc43320fc73f13fc7332
noncomputable def c2061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2061tll c2061tlr
noncomputable def c2061trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccfceff38033fc383ce0c3b30e3c3b3ce
noncomputable def c2061trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfffcc00fc03cccf
noncomputable def c2061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2061trl c2061trr
noncomputable def c2061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2061tl c2061tr
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2061t⟩
theorem c2061tll_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tll.values = true := by
  decide +kernel
theorem c2061tlr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tlr.values = true := by
  decide +kernel
theorem c2061tl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2061tll c2061tlr (by decide +kernel) c2061tll_closed c2061tlr_closed
theorem c2061trl_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trl.values = true := by
  decide +kernel
theorem c2061trr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061trr.values = true := by
  decide +kernel
theorem c2061tr_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2061trl c2061trr (by decide +kernel) c2061trl_closed c2061trr_closed
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2061tl c2061tr (by decide +kernel) c2061tl_closed c2061tr_closed
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 6149447397
noncomputable def c2062tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82ac04e76a55d80139da9ef6004e76a40780139da90000000ca040003aa32813f6004e76a7b05272dcd855940027360f05272dcd83c1400273600000000180000197546000780009ca8ec140027360009013976c
noncomputable def c2062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x82badcefb08003b73bec201fadcefb095dea73bec282ba9cefb08fdea73bec2ef7a9cefb08003a73bec200015194e08000273b91e000e04e7704fd865b9da9576196e76a7bd865b9da900000194e0807ea73bec2
noncomputable def c2062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32318922153) c2062tll c2062tlr
noncomputable def c2062trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cbab2fb050139b3782ac04e5aefb050000b27000e000e05c003baa381755940002c9c078000050f82ac000120ecab0000483ec149cefb695deb73bec2ef7adcefb08f05273beda3c14000120c07865d550f
noncomputable def c2062trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bdee5b986f3f7b96e61bd5dee5b986fef7a04e61bcfde813986f577a04e61bc07ee5b986f01fa04e61bcfd8272d567ef609cb559fbd800095673f60002559d5d8000956782ac002559e0ae813986f
noncomputable def c2062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032175414103) c2062trl c2062trr
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090576957122) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b902739755397272d0012ea8c0018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f60ab77b057607ec00782acaec1478280038000), c2062t⟩
theorem c2062tll_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tll.values = true := by
  decide +kernel
theorem c2062tlr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tlr.values = true := by
  decide +kernel
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32318922153) c2062tll c2062tlr (by decide +kernel) c2062tll_closed c2062tlr_closed
theorem c2062trl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trl.values = true := by
  decide +kernel
theorem c2062trr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062trr.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032175414103) c2062trl c2062trr (by decide +kernel) c2062trl_closed c2062trr_closed
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090576957122) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 6149447477
noncomputable def c2063tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfcc3c303c00c303003c00fc
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ff1ffc4c32f3c43f103c70f133c73f1
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2063tll c2063tlr
noncomputable def c2063trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ce3f3bfcef038cce3fcbff230383ce
noncomputable def c2063trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c2063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2063trl c2063trr
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2063t⟩
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tll.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tlr.values = true := by
  decide +kernel
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063trl_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063trl.values = true := by
  decide +kernel
theorem c2063trr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063trr.values = true := by
  decide +kernel
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2063trl c2063trr (by decide +kernel) c2063trl_closed c2063trr_closed
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 6149447497
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0fcec00ccc00f003c433f1000c0c0f000ff003f2
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 6149447537
noncomputable def c2065tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a60139da901e004e76a400901397ec0000000ca0400065f528153140027360f050009cd8000000006000780009ca800009cbeb23b050009cd8
noncomputable def c2065tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fa9cefb08f05273beb2ec149cefac8003a73bec200000194e080003ea5382576004e76a7bd80139da9000e04e7704000273b91e
noncomputable def c2065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088775495081) c2065tll c2065tlr
noncomputable def c2065trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14c50000b27ec140002c9c078000050f000e000e05c003e5f58173c14000120d8ab00004833f7a9cefb095dea73bec2ef7a9cefb0a0ab0000483
noncomputable def c2065trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61be0ae813986f3f7a04e61bd5de813986f5760002559fbd8000956701e09cbd55e0a600095673f60002559c07e813986f
noncomputable def c2065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032135611967) c2065trl c2065trr
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245906382530) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ce5f54e5e00240018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f7bd82bb03f6003c20a6760a3c14a6280038000), c2065t⟩
theorem c2065tll_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tll.values = true := by
  decide +kernel
theorem c2065tlr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tlr.values = true := by
  decide +kernel
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088775495081) c2065tll c2065tlr (by decide +kernel) c2065tll_closed c2065tlr_closed
theorem c2065trl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trl.values = true := by
  decide +kernel
theorem c2065trr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065trr.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032135611967) c2065trl c2065trr (by decide +kernel) c2065trl_closed c2065trr_closed
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245906382530) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 6149447557
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10ff33fc03f003003c30f0c3f30f1
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 6149447577
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f10ff33fc03f003003c30f0c3f30f1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cfce0f3b3ceff380cf
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 6149447597
noncomputable def c2068tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15660139da901e004e76a400901397ec0000000ca040003ea3281b3140027360f050009cd80000000060000065f518001e000272a3b050009cd8
noncomputable def c2068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x156ea73bec23f7a9cefb0a0ab273beb2000e9cefb0807ea73bec200000194e080005465382b76004e76a7bd80139da9000e04e7704000273b91e
noncomputable def c2068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088775495081) c2068tll c2068tlr
noncomputable def c2068trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b050000b2782ac04e58fc0038003817000efa8e05ecc50000b2782ac000120c078000050fef7a9cefb08f05000048362ac000120c07865f550f
noncomputable def c2068trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61bd56e813986f3f7a04e61bedde813986fb760002559fbd800095673c149cbed5d56600095673f60002559c07e813986f
noncomputable def c2068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41089739) c2068trl c2068trr
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481986) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72faa72f0012fa8c0018000), (unpackWindows 16 3 5 0xef7b6ef4fdeaadd01fb055bbd85bb03f6003c1566760a3c1566280038000), c2068t⟩
theorem c2068tll_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tll.values = true := by
  decide +kernel
theorem c2068tlr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tlr.values = true := by
  decide +kernel
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088775495081) c2068tll c2068tlr (by decide +kernel) c2068tll_closed c2068tlr_closed
theorem c2068trl_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trl.values = true := by
  decide +kernel
theorem c2068trr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068trr.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41089739) c2068trl c2068trr (by decide +kernel) c2068trl_closed c2068trr_closed
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 2) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481986) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 6152695217
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd033c433f10ffc4cff0000c00f30303c000f1
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03f300fc80fcec00cf0ff3
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 2) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2070M : Machine 4 := unpackMachine4 6152719217
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1dd98e76a7bd70139da972ac04e76a4fd70139da90000ca8ca040770139da9575c04e76a7ae52731cd855940027360ee52731cd83b9400273600000000180000196546000770009ca8eb9400273600000003281
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72bb1cefae8003c73beba01fb1cefae95dea73beba72ba9cefae8fdea73bebaef7a9cefae8003a73beba00015194e08000273b91e002404e59b55d76639da9ef5d98e76a40038139db900000194e0807ea73beba
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088612965801) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cb2b2dcab01398b3eb9404e6d1fae50000b27000e000dc5c003b2a371755940002c9c077000050f72ac000120ecab0000483eb949cefb695dec73bebaef7b1cefae8ee5273beda3b94000120c077659550f
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bdee63976f3f7b98e5dbd5dee63976fef7a04e5dbcfde813976f577a04e5dbc07ee63976f01fa04e5dbcfd72731567ef5c9cc559fbd700095673f5c002559d5d7000956772ac002559dcae813976f
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023585471319) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090593734330) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x663902739655398a72c0012ca8c0018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5cab77ae575c7eb80772acaeb9477280038000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088612965801) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023585471319) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090593734330) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 6152759217
noncomputable def c2071tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2071tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc40fdc3f73fd
noncomputable def c2071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2071tll c2071tlr
noncomputable def c2071trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cfceffc83cecf3bfce
noncomputable def c2071trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2071trl c2071trr
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2071t⟩
theorem c2071tll_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tll.values = true := by
  decide +kernel
theorem c2071tlr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tlr.values = true := by
  decide +kernel
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2071tll c2071tlr (by decide +kernel) c2071tll_closed c2071tlr_closed
theorem c2071trl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071trl.values = true := by
  decide +kernel
theorem c2071trr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071trr.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2071trl c2071trr (by decide +kernel) c2071trl_closed c2071trr_closed
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 6152775217
noncomputable def c2072tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9575c04e76a40000003281000196d4a040770139da93b940027363ae50009cd8000000006000770009ca800009cb6b215050009cd8
noncomputable def c2072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f7a9cefae8003a73beba01fa9cefae9caea73beba00000194e0800036a538272a004e76a40038139db9002404e5bb4000273b91e
noncomputable def c2072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2072tll c2072tlr
noncomputable def c2072trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae50000b2754140002c9c077000050f000e000dc5c003e5b57173b94000120dcab0000483ef7a9cefae8ee5273bec2eb949cefb0a0ab0000483
noncomputable def c2072trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e5dbdcae813976f3f7a04e5dbd5de813976fef5c002559dca8000956701dc9cb555cfd70009567575c002559c07e813976f
noncomputable def c2072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023545677879) c2072trl c2072trr
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1502877040314) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9ce5b54e5a00240018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5ca877ae575c7eb80772a0aeb9477280038000), c2072t⟩
theorem c2072tll_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tll.values = true := by
  decide +kernel
theorem c2072tlr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tlr.values = true := by
  decide +kernel
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2072tll c2072tlr (by decide +kernel) c2072tll_closed c2072tlr_closed
theorem c2072trl_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trl.values = true := by
  decide +kernel
theorem c2072trr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072trr.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023545677879) c2072trl c2072trr (by decide +kernel) c2072trl_closed c2072trr_closed
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 2) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1502877040314) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 6152799217
noncomputable def c2073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9b75c04e76a400000032810000da8ca040770139da93b940027363ae50009cd80000000060000065b518001dc00272a2d050009cd8
noncomputable def c2073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73bebab77a9cefae8003a73beba01fa9cefae956ea73beba00000194e08000546538255a004e76a40038139db9002404e5bb4000273b91e
noncomputable def c2073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2073tll c2073tlr
noncomputable def c2073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d050000b2772ac04e60dc0038003717000eda8dc5fae50000b2782ac000120c077000050f72ac9cefb08ee5000048372ac000120c07765b550f
noncomputable def c2073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e5dbd56e813976f3f7a04e5dbedde813976fef5c002559d56800095673b949cb6d5cfd70009567b75c002559c07e813976f
noncomputable def c2073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41081547) c2073trl c2073trr
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72daa72d0012da8c0018000), (unpackWindows 16 3 5 0xef7b6ef4fdeaadd01fae55956877aeb75c7eb80775a0aeb9477280038000), c2073t⟩
theorem c2073tll_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tll.values = true := by
  decide +kernel
theorem c2073tlr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tlr.values = true := by
  decide +kernel
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2073tll c2073tlr (by decide +kernel) c2073tll_closed c2073tlr_closed
theorem c2073trl_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trl.values = true := by
  decide +kernel
theorem c2073trr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073trr.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41081547) c2073trl c2073trr (by decide +kernel) c2073trl_closed c2073trr_closed
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 2) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 6155847237
noncomputable def c2074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3300f1c3c400c00c00f0c3c00cc
noncomputable def c2074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2074tll c2074tlr
noncomputable def c2074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2074trl c2074trr
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2074t⟩
theorem c2074tll_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tll.values = true := by
  decide +kernel
theorem c2074tlr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tlr.values = true := by
  decide +kernel
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2074tll c2074tlr (by decide +kernel) c2074tll_closed c2074tlr_closed
theorem c2074trl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trl.values = true := by
  decide +kernel
theorem c2074trr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trr.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2074trl c2074trr (by decide +kernel) c2074trl_closed c2074trr_closed
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 6155847277
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 6155847297
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40cc00c00f0c3c30cc
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 6155847337
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x59d24f863490001c02618d25641d24f863494164095196ca400000000c5010164095196ca5659025465b2959028025465e107520093e13059d48024f84c0a79e0002541c0000000000c01029e0002541c00748000984c1029e00951978
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x59465b750964165196dd4259641465b74a805905196dd2a41641465b74a9640a00025e3e59028000078980000003147020000098635879029e000007025967493e18d25640a25465b7929e7800001c09029e00001e26
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287647464973129) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1641624f8508e59640024f2a1800160098508e0164000092a1905963e18d67659658f86359d905900093ca8659058f86359d965903e18d67600058f86359d805903e18d67641659465b750965965196dd4241640f86359d805963e18d676
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x41674951949bd659d2546526f59074951949bd075200950c6759d480254319c059d2546526f0001c0003485c748c00000903007480000303ca787000009034165893e14239659624f8508e79e1c0000240dd48c00024f53
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6142423486606) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6143172074818) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x24f8402612546402540093c00090000c0000), (unpackWindows 20 3 6 0x29e79029e59675059d01675641d59659059601659641600059675241d4801d259641059001641640a0001c0000), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287647464973129) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6142423486606) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6143172074818) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 6155847377
noncomputable def c2078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3200fc833f1000c8033200f300fcc000c0c0f00033000f1
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c33f30ffccc00fc00cc30330033803ce03f3830f3
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2078t⟩
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 6155847397
noncomputable def c2079tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2948c0093e588a52300009962123220002658875230024f962001d2000265300000000000c0102a00002541c01640951f64a1d48c00026588
noncomputable def c2079tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1651f65b414a94893e59cc5da5224f96731a694893e59cc69a520099673101d4802659cc52a52009967317694802659cc4075224f96731
noncomputable def c2079tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c2079tlll c2079tllr
noncomputable def c2079tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1da522659e932590280000809807522659e9324a9489967a4c80000003147027523002659e26948c0099678940a8000001c0800002659d61e
noncomputable def c2079tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74f967a529da692659e94aa69a49967a52807692659e94a000749967a529d4a92659e94aa52a49967a5292a692659e94a
noncomputable def c2079tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 732627574843698) c2079tlrl c2079tlrr
noncomputable def c2079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30074824521) c2079tll c2079tlr
noncomputable def c2079trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa8070000090300001f65b7568059000024a960005802654279da693e59e94aa52a4f967a52807693e59e94a4a9a4f967a52a9a693e59e94a
noncomputable def c2079trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c8800093d4d232200002227a5230000988fc00070000d21748c880000240cc8a200000903007480000303e948c00002227
noncomputable def c2079trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128144644245763) c2079trll c2079trlr
noncomputable def c2079trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d4a90099529fa69480009325dda520093cc97a6948024f325d2a5200024c970007547d949bdd48c0095227f5902802547e0dda5200024c97
noncomputable def c2079trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xa69a493e54a7d2a6924f9529f769a493e54a7e9a690099529f01da402654a7d2a690099529f769a402654a7c076924f9529f
noncomputable def c2079trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 726403533853343) c2079trrl c2079trrr
noncomputable def c2079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8049394175079) c2079trl c2079trr
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 515298337352010) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x93e500994951f51f6402540093c00090000c0000), (unpackWindows 21 3 6 0x29a69769a52a6901da694a9752a5232240a80001d0005a9a52769492a5201d4801d201642948c75231640a0001c0000), c2079t⟩
theorem c2079tlll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlll.values = true := by
  decide +kernel
theorem c2079tllr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tllr.values = true := by
  decide +kernel
theorem c2079tll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c2079tlll c2079tllr (by decide +kernel) c2079tlll_closed c2079tllr_closed
theorem c2079tlrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrl.values = true := by
  decide +kernel
theorem c2079tlrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlrr.values = true := by
  decide +kernel
theorem c2079tlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 732627574843698) c2079tlrl c2079tlrr (by decide +kernel) c2079tlrl_closed c2079tlrr_closed
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30074824521) c2079tll c2079tlr (by decide +kernel) c2079tll_closed c2079tlr_closed
theorem c2079trll_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trll.values = true := by
  decide +kernel
theorem c2079trlr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trlr.values = true := by
  decide +kernel
theorem c2079trl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128144644245763) c2079trll c2079trlr (by decide +kernel) c2079trll_closed c2079trlr_closed
theorem c2079trrl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrl.values = true := by
  decide +kernel
theorem c2079trrr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trrr.values = true := by
  decide +kernel
theorem c2079trr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 726403533853343) c2079trrl c2079trrr (by decide +kernel) c2079trrl_closed c2079trrr_closed
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8049394175079) c2079trl c2079trr (by decide +kernel) c2079trl_closed c2079trr_closed
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 515298337352010) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 6155847477
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f2ffc4032c0cb3f2
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3803330cf3ce033b0ce0f38fce
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 6155847537
noncomputable def c2081tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f303f030fc3c3f0303c3c0f0000c000f0c03c003f0
noncomputable def c2081tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc433f1ccfc4f3f1c0fc4c3f1003c700f100fc7c3f1
noncomputable def c2081tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c2081tlll c2081tllr
noncomputable def c2081tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcbfff1000c803f20ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c2081tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff20ffcb3ff23ffc8cff2f0fc80ff2c3fcbcff2
noncomputable def c2081tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2081tlrl c2081tlrr
noncomputable def c2081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2081tll c2081tlr
noncomputable def c2081trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f380fcec3f38cfcec0f38c3ce0033b00ce00f3bc3ce
noncomputable def c2081trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000fc003cc00f000cf0033cff38ffcefff383033
noncomputable def c2081trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2081trll c2081trlr
noncomputable def c2081trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cfcc33c03cf3033fc0cf0c33f03cf
noncomputable def c2081trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c2081trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c2081trrl c2081trrr
noncomputable def c2081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c2081trl c2081trr
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2081t⟩
theorem c2081tlll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlll.values = true := by
  decide +kernel
theorem c2081tllr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tllr.values = true := by
  decide +kernel
theorem c2081tll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c2081tlll c2081tllr (by decide +kernel) c2081tlll_closed c2081tllr_closed
theorem c2081tlrl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlrl.values = true := by
  decide +kernel
theorem c2081tlrr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlrr.values = true := by
  decide +kernel
theorem c2081tlr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2081tlrl c2081tlrr (by decide +kernel) c2081tlrl_closed c2081tlrr_closed
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2081tll c2081tlr (by decide +kernel) c2081tll_closed c2081tlr_closed
theorem c2081trll_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trll.values = true := by
  decide +kernel
theorem c2081trlr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trlr.values = true := by
  decide +kernel
theorem c2081trl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2081trll c2081trlr (by decide +kernel) c2081trll_closed c2081trlr_closed
theorem c2081trrl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trrl.values = true := by
  decide +kernel
theorem c2081trrr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trrr.values = true := by
  decide +kernel
theorem c2081trr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c2081trrl c2081trrr (by decide +kernel) c2081trrl_closed c2081trrr_closed
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c2081trl c2081trr (by decide +kernel) c2081trl_closed c2081trr_closed
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 6155847557
noncomputable def c2082tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c2082tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2082tll c2082tlr
noncomputable def c2082trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2082trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2082trl c2082trr
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082tll_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tll.values = true := by
  decide +kernel
theorem c2082tlr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tlr.values = true := by
  decide +kernel
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2082tll c2082tlr (by decide +kernel) c2082tll_closed c2082tlr_closed
theorem c2082trl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trl.values = true := by
  decide +kernel
theorem c2082trr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trr.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2082trl c2082trr (by decide +kernel) c2082trl_closed c2082trr_closed
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 6155847577
noncomputable def c2083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c40fc00c00f0c3c30fc
noncomputable def c2083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f23fc7ff100cb3f2
noncomputable def c2083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2083tll c2083tlr
noncomputable def c2083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03330ccfcec3383cecf3bfce
noncomputable def c2083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2083trl c2083trr
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083tll_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tll.values = true := by
  decide +kernel
theorem c2083tlr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tlr.values = true := by
  decide +kernel
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2083tll c2083tlr (by decide +kernel) c2083tll_closed c2083tlr_closed
theorem c2083trl_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trl.values = true := by
  decide +kernel
theorem c2083trr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083trr.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2083trl c2083trr (by decide +kernel) c2083trl_closed c2083trr_closed
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 6155847597
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x7694802659cc69a520099673100000000314040752009967313294802659cc5d48c00026588a52300009962005902557d9280000000000c0102a00002551c00748000994c0c88e00026588
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x769a49967a52a9a692659e94a48ca49967a52807692659e94a329a49967a52800002659d61e590280000809902a0000007020005957d96d040007009967490000000c51c08001d2659e94a
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320103922624313) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0xa52300000889cc88e0000222788e880000240c01d200000c0f0001c0003485ca807000009031d2300000240c059000024a96752309967a62a948c2659e98a0005802654279232200000903
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x769a402654a7e9a690099529f48ca402654a7c07690099529f329a402654a7cca5200024c97769480009325dd48c0095627f01d48955f319c001d55f6526f5902802557e0e9a5200024c97
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320103912722007) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2107039066) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x2652557d57d90095400090000c0000), (unpackWindows 21 3 6 0x29a69769a4ca6901da5232948c8902a0000740016a6949da523294807520074805903223a948c75231640a0001c0000), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320103922624313) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320103912722007) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2107039066) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 6159047217
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83cecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333f3bfce003f0cf
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 6165447217
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40cf10cfc4cff0000c00f30303c000f1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33f0ff303f3b0033c0fccc00f
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 6168671217
noncomputable def c2087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f310cc7331fcc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2ff340f233cb3cdfc343cdcc34ff1ffc430d3c34fcd
noncomputable def c2087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2087tll c2087tlr
noncomputable def c2087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f3c3cc33300cf033ccccfce0f3b3ce333bff2033b0cef33bfce
noncomputable def c2087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c2087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2087trl c2087trr
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087tll_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tll.values = true := by
  decide +kernel
theorem c2087tlr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tlr.values = true := by
  decide +kernel
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2087tll c2087tlr (by decide +kernel) c2087tll_closed c2087tlr_closed
theorem c2087trl_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trl.values = true := by
  decide +kernel
theorem c2087trr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087trr.values = true := by
  decide +kernel
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2087trl c2087trr (by decide +kernel) c2087trl_closed c2087trr_closed
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 6168695217
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f340cf2033c433f10ffc43ff003cc4c0f0000c00f3033fc000f1
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f33c3c3f0f30fcf0ff303f3b0033c0fcccff3
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 6168719217
noncomputable def c2089tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cc5572fcd8b3140027363ac50009cd83b155cbf360003e775cb000000000600000660918001d800272a0ec50009cd8
noncomputable def c2089tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bd60139da9559804e76a4fd60139da9b75804e76a40006eb981d0000000ca04000412328100019dc8a040760139da9
noncomputable def c2089tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4038702857432) c2089tlll c2089tllr
noncomputable def c2089tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x273b91e00000194e0800024653820001b914e0bbd665f9da9559997e76a4fd665f9da9b75997e76a40038139db1
noncomputable def c2089tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ab3f3beb2b77a9cefacbbdea73beb2000efcefac956ea73beb262ac9cefacacab273beb201fa9cefac8fdea73beb2
noncomputable def c2089tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980663986) c2089tlrl c2089tlrr
noncomputable def c2089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782313385) c2089tll c2089tlr
noncomputable def c2089trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76000050f3b14000120d8ab000048300015cc120eddebf3beb201fafcefac956ebf3beb23f7afcefacbbdebf3beb2
noncomputable def c2089trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76273bacb3b155cc2c9fac56eb9b3f62adbae5f0ecc50000b27000e000d85c003c123617000f9dc985fac50000b27
noncomputable def c2089trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31782376719) c2089trll c2089trlr
noncomputable def c2089trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cab013966fb7595cbd59fbd6572f56762ad9dd559fbd600095675598002559cfd60009567b758002559cfd6572f567
noncomputable def c2089trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bdee5f966f55bb97e59bcfdee5f966fb77b97e59bfbde813966f55ba04e59bcfde813966fb77a04e59bc07ee5f966f
noncomputable def c2089trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33958368879) c2089trrl c2089trrr
noncomputable def c2089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470262131543) c2089trl c2089trr
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069625745074) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x273bdd7397e409ce775cee55cc2b97e6090013048c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7aab7407ed95662addeb2dd61fac559803b1565758ab31476280038000), c2089t⟩
theorem c2089tlll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlll.values = true := by
  decide +kernel
theorem c2089tllr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tllr.values = true := by
  decide +kernel
theorem c2089tll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4038702857432) c2089tlll c2089tllr (by decide +kernel) c2089tlll_closed c2089tllr_closed
theorem c2089tlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrl.values = true := by
  decide +kernel
theorem c2089tlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrr.values = true := by
  decide +kernel
theorem c2089tlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980663986) c2089tlrl c2089tlrr (by decide +kernel) c2089tlrl_closed c2089tlrr_closed
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782313385) c2089tll c2089tlr (by decide +kernel) c2089tll_closed c2089tlr_closed
theorem c2089trll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trll.values = true := by
  decide +kernel
theorem c2089trlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trlr.values = true := by
  decide +kernel
theorem c2089trl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31782376719) c2089trll c2089trlr (by decide +kernel) c2089trll_closed c2089trlr_closed
theorem c2089trrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrl.values = true := by
  decide +kernel
theorem c2089trrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrr.values = true := by
  decide +kernel
theorem c2089trr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33958368879) c2089trrl c2089trrr (by decide +kernel) c2089trrl_closed c2089trrr_closed
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470262131543) c2089trl c2089trr (by decide +kernel) c2089trl_closed c2089trr_closed
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069625745074) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 6168751217
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f310cc7331fcc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2fff40f233cb3fdfcf43fdccf4ff1ffc433d3cf4ffd
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f3c3cc33300cf033ccccfce0f3b3ce333bff2033b0cef33bfce
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3ff0fcc3cf0ff03c00fc03cc0f0c3c0cf
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 6168759217
noncomputable def c2091tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15460137ca90000000ca040005f30281000199dde768c50009bd0000000006000760009ba8000f7cceec36c50009bd0
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6f69be76c9eaa26f9db255369be76c80006605382ded804df2a40038137cb100000194e0800026f981e
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2866355076265) c2091tll c2091tlr
noncomputable def c2091trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d89be670e8c50000a27db14000289c00380036173b14000120d8aa000048301d8000143c003df30617
noncomputable def c2091trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef604dd99d54d8137667a6f604dd99c007df3355f5518002557e9b6000955fded8002557deaa0137667
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65807555151) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830480608690) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9be409bdf33be6000240018000), (unpackWindows 14 3 5 0x37bdd37b5536f550007ef6ca6d8aa3007601eadb1546280038000), c2091t⟩
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  decide +kernel
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2866355076265) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65807555151) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830480608690) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 6168775217
noncomputable def c2092tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1bae62740760139da90000000ca04000662328100019dc8a04ec50009cd8b31400273600760009ca8000000006000005731180000f9dd72c3ac50009cd8
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fa9cefac956ea73beb200009cee478003a73beb272ac9cefac8000006538200011194e0bbd60139da93f5804e76a6dd60139da9000e04e76c40006e45382
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470490713513) c2092tll c2092tlr
noncomputable def c2092trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb140002c9cec56eb9747000f988d85c003e772617b3140002c9c076000050f01d95cc543cec50000483b77a9cefacbbdea73beb262ac000120c0038003617
noncomputable def c2092trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb77a04e59bfbde813966f01fa04e59bd56e813966f3f7a04e59bfbd60009567629d9dd559cfd6000956753949ceed5d5660009567b758002559dcab013966f
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31716522699) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179890) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x139deeb902739dd73b957310013988c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7aab7407eb956629ddeb2dd61fac559803b14e5758ab31476280038000), c2092t⟩
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tll.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlr.values = true := by
  decide +kernel
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470490713513) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trl.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trr.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31716522699) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179890) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2093M : Machine 4 := unpackMachine4 6168799217
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x760139da9559804e76a400067722810000000ca0400045232810001bae6274ec50009cd8b31400273600760009ca8000000006000006629180000f9dd72c3ac50009cd8
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x156ea73beb23f7a9cefac9cab273beb2000e9cefac98ab273beb201fa9cefac800024653820001b914e080038139db1b75804e76a7bd60139da900000194e08000273b91e
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088238624169) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec55731b2762adbae5d1ecc50000b27000f148d85c003e772617eb140002c9c076000050f01d998a543d8ab0000483ef7a9cefac8ec5000048300015cc520c0038003617
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb77a04e59bfbde813966f01fa04e59bd56e813966f3f7a04e59bfbd60009567559d9dd559cfd60009567b3949ceed5d5660009567b758002559dcab013966f
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31716522699) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481970) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9cef75c8139ceeb9dcab98e6290013148c0018000), (unpackWindows 19 3 5 0x1def6dde9fbd55ba03f5cab3156559ddeb2dd61fac559803b2ce5758ab31476280038000), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088238624169) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31716522699) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481970) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 6171847237
noncomputable def c2094tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccfc000cc0330f000c033003c03f0
noncomputable def c2094tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c2094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2094tlll c2094tllr
noncomputable def c2094tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ff1c3c43f1cfc7ff1
noncomputable def c2094tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbf320ccb3323cc83f2
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2094tlrl c2094tlrr
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2094tll c2094tlr
noncomputable def c2094trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0efc3830ec038c0ef03b30e
noncomputable def c2094trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc333f3bfce00cfc33
noncomputable def c2094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2094trll c2094trlr
noncomputable def c2094trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cff333cfcf30fcfff3
noncomputable def c2094trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c2094trrl c2094trrr
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2094t⟩
theorem c2094tlll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlll.values = true := by
  decide +kernel
theorem c2094tllr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tllr.values = true := by
  decide +kernel
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2094tlll c2094tllr (by decide +kernel) c2094tlll_closed c2094tllr_closed
theorem c2094tlrl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlrl.values = true := by
  decide +kernel
theorem c2094tlrr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlrr.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2094tlrl c2094tlrr (by decide +kernel) c2094tlrl_closed c2094tlrr_closed
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trll.values = true := by
  decide +kernel
theorem c2094trlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trlr.values = true := by
  decide +kernel
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2094trll c2094trlr (by decide +kernel) c2094trll_closed c2094trlr_closed
theorem c2094trrl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trrl.values = true := by
  decide +kernel
theorem c2094trrr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trrr.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c2094trrl c2094trrr (by decide +kernel) c2094trrl_closed c2094trrr_closed
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 6171847277
noncomputable def c2095tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc3303f000c00f0c3c33f0
noncomputable def c2095tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c2095tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2095tlll c2095tllr
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2095tll c2095tlr
noncomputable def c2095trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bf0e0c3b30e3c380ce
noncomputable def c2095trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c2095trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2095trll c2095trlr
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2095t⟩
theorem c2095tlll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlll.values = true := by
  decide +kernel
theorem c2095tllr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tllr.values = true := by
  decide +kernel
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2095tlll c2095tllr (by decide +kernel) c2095tlll_closed c2095tllr_closed
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trll.values = true := by
  decide +kernel
theorem c2095trlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trlr.values = true := by
  decide +kernel
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2095trll c2095trlr (by decide +kernel) c2095trll_closed c2095trlr_closed
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 6171847297
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30ccc03330cc0fc003003c30f0cfc3ccc
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 6171847337
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80cf10cfc43ff133fc00fcc000c00f30303c000f1
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f33c3c30cf0cfcf0ff303f3b0033c0fcc3ff3
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 6171847377
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30ccc03330cc0fc003003c30f0cfc3ccc
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 6171847397
noncomputable def c2099tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ce56eadcd8b3940027363ae50009cd83b95bab73600770009ca800000000600000560918000019dd6070ee50009cd8
noncomputable def c2099tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd56e76a6dd70139da9ef5c04e76a6d670139da90000000ca04000412328101dc04e76a4fd70139da9
noncomputable def c2099tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047317425368) c2099tlll c2099tllr
noncomputable def c2099tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cee478000246538200019dc8e080038139db93f5d56e76a6dd755b9da9ef5d56e76a40000065382
noncomputable def c2099tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55acdcefaebbdea73beba000edcefae8fdea73beba55ac9cefae807ea73bebab5ba9cefaeaddea73beba
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980663994) c2099tlrl c2099tlrr
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120115195305) c2099tll c2099tlr
noncomputable def c2099trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77560950f72ac000120c0006eb048301dc000143fbdeb73bebab5badcefae8fdeb73bebab77adcefae8ee50000483
noncomputable def c2099trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ac9ceed5dcab67756c3000e9ceeb2cee56eb0b27000f048dc5ece50000b27eb940002c9fae56775b37
noncomputable def c2099trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2099trll c2099trlr
noncomputable def c2099trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa04e5dbfbd76ead56755ac04e5dbcfd76ead5673f5c002559edd70009567ef5c002559edd76ead567
noncomputable def c2099trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7b56e5dbcfded5b976fb77b56e5dbc07ed5b976f3f7a04e5dbedde813976fef7a04e5dbed6ed5b976f
noncomputable def c2099trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3122039854959) c2099trrl c2099trrr
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120025343335) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34015002298) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9ceeadc8139ceebbac3756d6090013048c0018000), (unpackWindows 17 3 5 0x77bdb77a7ef6d6e80fd55ace55bbd75bae3f5d6b3807775cab39477280038000), c2099t⟩
theorem c2099tlll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlll.values = true := by
  decide +kernel
theorem c2099tllr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tllr.values = true := by
  decide +kernel
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047317425368) c2099tlll c2099tllr (by decide +kernel) c2099tlll_closed c2099tllr_closed
theorem c2099tlrl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlrl.values = true := by
  decide +kernel
theorem c2099tlrr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlrr.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980663994) c2099tlrl c2099tlrr (by decide +kernel) c2099tlrl_closed c2099tlrr_closed
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120115195305) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trll.values = true := by
  decide +kernel
theorem c2099trlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trlr.values = true := by
  decide +kernel
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2099trll c2099trlr (by decide +kernel) c2099trll_closed c2099trlr_closed
theorem c2099trrl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trrl.values = true := by
  decide +kernel
theorem c2099trrr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trrr.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3122039854959) c2099trrl c2099trrr (by decide +kernel) c2099trrl_closed c2099trrr_closed
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120025343335) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34015002298) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 6171847477
noncomputable def c2100tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c2100tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c2100tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2100tlll c2100tllr
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2100tll c2100tlr
noncomputable def c2100trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bcce0f3bf0e0c3b30e3c38cce
noncomputable def c2100trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c2100trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2100trll c2100trlr
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tlll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlll.values = true := by
  decide +kernel
theorem c2100tllr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tllr.values = true := by
  decide +kernel
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2100tlll c2100tllr (by decide +kernel) c2100tlll_closed c2100tllr_closed
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trll.values = true := by
  decide +kernel
theorem c2100trlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trlr.values = true := by
  decide +kernel
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2100trll c2100trlr (by decide +kernel) c2100trll_closed c2100trlr_closed
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 6171847497
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6f69be76c80fa26f9db27d369be76c80005f30382000e04df2c4000006538200009be607a9b60137ca90000000ca05f460137ca9a3140026f40000000018000017ccde700760009ba8db140026f437b60137ca9
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd81376677d3604dd99e9bd8137667ded8002557df46000955fa6d8002557c0fa0137667000e9be670e8c50000a27db14000289c076000050f3b14000120d8aa0000483000e000d85c007a6f9a4f
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830480608690) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26f9026e00240018000), (unpackWindows 13 3 5 0x6f7ba6f6fa6c0fa000fded94db1f4600ecdb1546280038000), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830480608690) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 6171847537
noncomputable def c2102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x770139da9659c04e76a7ae50009cd80000000ca04000562328101dc00272a0ee50009cd8000000006000006eb118000019dd6272ce50009cd8
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ea73beba65ba9cefae8000273b91e000e9cefae94cb273beba00000194e080004465382b75c04e76a7bd70139da9000e04e76e40006772382
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088507059625) c2102tll c2102tlr
noncomputable def c2102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae50000b273b959dd591c0038003717000f588dc5ece50000b2772ac000120c077000050fb77a9cefaebbdea73beba3b94000120c0776eb150f
noncomputable def c2102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dde813976fef7a04e5dbc07e813976f65ba04e5dbcfde813976fb75c002559fbd7000956772989ceed5d96700095673f5c002559d4cb013976f
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179898) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4e7604e73baeeb10013588c0018000), (unpackWindows 17 3 5 0x77bdb77a7ef596e80fd532ddebadd71fae659c03b9ca675cab39477280038000), c2102t⟩
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tll.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlr.values = true := by
  decide +kernel
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088507059625) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trl.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trr.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179898) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 6171847557
noncomputable def c2103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dd70139da90000000ca040006eb1281659c04e76a6ce50009cd800000000600000677589c01dc00272a3ae50009cd8
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb77a9cefae9ccb273beba65ba9cefae80006772382000e04e76e4000006538200015894e08000273b91e
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2103tll c2103tlr
noncomputable def c2103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd9dd591ece50000b27eb940002c9c00380037173b94000120dcab000048301dc000143c003eeb1717
noncomputable def c2103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7a04e5dbd96e813976fb77a04e5dbfbd700095673b989ceed5d9670009567b75c002559dccb013976f
noncomputable def c2103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2103trl c2103trr
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9cec09ce775dd6200240018000), (unpackWindows 13 3 5 0x77bdb77acb75ccb77aeb75ccb380771dcceb9567280038000), c2103t⟩
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tll.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlr.values = true := by
  decide +kernel
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103trl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trl.values = true := by
  decide +kernel
theorem c2103trr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trr.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2103trl c2103trr (by decide +kernel) c2103trl_closed c2103trr_closed
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 6171847577
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4ffc0ff33fcfff0cfc03f30fc0fc003003c30f0cfc3cfc
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 6171847597
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x659c04e76a4fd70139da90000000ca04000452328101dc04e76a4ee50009cd8b3940027360000677589c00000000600000562918001dc00272a3ae50009cd8
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x196ea73beba3f7a9cefae8003a73bebab32c9cefae807ea73beba00009194e080006772382ef5c04e76a40038139db900000194e08000273b91e
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3150091361705) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b95bac6c9dcab6775647000f148dc5ece50000b27eb940002c9c077000050f01dd58a543dcab0000483ef7a9cefae8ee500004830001bac520c0038003717
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dde813976fef7a04e5dbc07e813976f65ba04e5dbcfde813976fb75c002559fbd7000956755989ceed5d96700095673f5c002559eccb013976f
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481978) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x273b02739dd7758d6290013148c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7acb7407ed99672addebadd71fae659c03b956675cab39477280038000), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3150091361705) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481978) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 6175047217
noncomputable def c2106tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93155bc6b232c50009ac83b155bc6b20ec50009ac8000000006000005dc918001d80026aa24c50009ac8
noncomputable def c2106tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d978d6ea65960135ba9ce5804d6ea55260135ba90000000ca04000392328101d804d6ea4f960135ba9
noncomputable def c2106tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488946789064) c2106tlll c2106tllr
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62a51adf2cb39ca6b7cb2000f1adf2c8f9ca6b7cb201f29adf2c952ca6b7cb296729adf2c8003a6b7cb200009194e0800026b771e000e04d6ec4f965e35ba9965978d6ea73965e35ba900000194e098a926b7cb2
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453408345001) c2106tll c2106tlr
noncomputable def c2106trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d8000143d8a9000048300015bb920f39cc6b7cb254b31adf2c8f9cc6b7cb296731adf2c8ec50000483
noncomputable def c2106trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5498002555d8a926b78bbcb149ade51f2c50000927000e000d85c003b9236179314000249cec556ee927
noncomputable def c2106trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31773725967) c2106trll c2106trlr
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce7378d597cf9cde3565f967378d597c07cde3565f967204d597f39c813565f54b378d597d52c813565f62a404d597c07c813565f96595bc555e5960009557ce58002555cf9656f1557ce595bc555cf9c813565f
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071057507671) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33494367410) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x135bde35026b5bc6b775dc90012e48c0018000), (unpackWindows 16 3 5 0xce732ce4f9caa5901f2c54b3964b2c3e58a930076658a931476280038000), c2106t⟩
theorem c2106tlll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlll.values = true := by
  decide +kernel
theorem c2106tllr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tllr.values = true := by
  decide +kernel
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488946789064) c2106tlll c2106tllr (by decide +kernel) c2106tlll_closed c2106tllr_closed
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  decide +kernel
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453408345001) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trll.values = true := by
  decide +kernel
theorem c2106trlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trlr.values = true := by
  decide +kernel
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31773725967) c2106trll c2106trlr (by decide +kernel) c2106trll_closed c2106trlr_closed
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071057507671) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33494367410) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 6181447237
noncomputable def c2107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333000c00c00f0c3c300c
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2107tll c2107tlr
noncomputable def c2107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cc3fecfc8ff2ffcb3fe
noncomputable def c2107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tll.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tlr.values = true := by
  decide +kernel
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trl.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trr.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 6181447297
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13f33fcc333003003c30f0f3330f1
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 6181447337
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f10ffc433cc0ff3000f1333c0cff0000c00c30303c00f0c
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303ccf0fc3ccf03f303ffb0033c30cf0ff3
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 6181447397
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x780139da93f6004e76a4009813976c0000000ca0400065b92813c140027363b050009cd8000000006000780009ca800009cb73415650009cd8
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73bec2577a9cefb08003a73bec201fa9cefb0a0aea73bec200000194e080003725382ef6004e76a60ab0139da9000e04e7704000273b99e
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501092355497) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15650000b273c1404e6cdc0038003817000f96e605fb050000b2782ac000120ecab00004833c149cefb6bb05273beda3c14000120c078000050f
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15de813986fef7a04e61bc07e813986f82ba04e61bcfde813986fef60002559e0ab000956700009cba93cfd800095675760002559c078272d567
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685638331) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156290) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32dc81394e5a00240018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f60ab77b057607ec00782acaec1478280038000), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501092355497) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685638331) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156290) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 6181447497
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc400f10cfc4f3f10cff0f3fc000c0c0f0f03c3f3fc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33fc00f0c33cf0cfffffb003303ff83ffe3fff8c00f
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 6181447537
noncomputable def c2112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ea3281531804e76a7b050009cd8002604e5fb0000000328100009cbeb318c50009cd80000000060000065f518001e000272a0f050009cd8
noncomputable def c2112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ea73bec2533a9cefb08000273b99e82989cefac8003a73bec2000e04e770400000653823f6004e76a59d80139da9ef6004e76a40005465382
noncomputable def c2112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32213540265) c2112tll c2112tlr
noncomputable def c2112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18c50000b27ec140002c9c07865f550f000e000e05c003bea381762ac000120e0ab0000483677a9cefb0bbdea73bec23c14000120c078000050f
noncomputable def c2112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61bd4ce813986f3f7a04e61bd9de813986f6760002559fbd800095673c149cbd95d4c600095673f60002559c07e813986f
noncomputable def c2112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243584824895) c2112trl c2112trr
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179906) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72faa72f0012fa8c0018000), (unpackWindows 16 3 5 0xef7acef4fdea99d01fbdec19d81fb001e0a6320a6760a3c14c6280038000), c2112t⟩
theorem c2112tll_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tll.values = true := by
  decide +kernel
theorem c2112tlr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tlr.values = true := by
  decide +kernel
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32213540265) c2112tll c2112tlr (by decide +kernel) c2112tll_closed c2112tlr_closed
theorem c2112trl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trl.values = true := by
  decide +kernel
theorem c2112trr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trr.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243584824895) c2112trl c2112trr (by decide +kernel) c2112trl_closed c2112trr_closed
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179906) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 6181447577
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13ff3ffc33f003003c30f0f3f30f1
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 6181447597
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13ff3ffc33f003003c30f0f3f30f1
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 6184711217
noncomputable def c2115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00f0c3c30f1
noncomputable def c2115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8fcdffc4ccdf337fcd
noncomputable def c2115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2115tll c2115tlr
noncomputable def c2115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cc3feccf8f3efcfb3fe
noncomputable def c2115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2115trl c2115trr
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tll_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tll.values = true := by
  decide +kernel
theorem c2115tlr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tlr.values = true := by
  decide +kernel
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2115tll c2115tlr (by decide +kernel) c2115tll_closed c2115tlr_closed
theorem c2115trl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115trl.values = true := by
  decide +kernel
theorem c2115trr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115trr.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2115trl c2115trr (by decide +kernel) c2115trl_closed c2115trr_closed
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 6184719217
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9575c04e76a40000003281000198e4a040770139da93b940027363ae50009cd8000000006000770009ca800009cc73415650009cd8
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73beba577a9cefae8003a73beba01fa9cefae9caea73beba00000194e08000472538272ac04e76a40038139db9002604e59b4000273b99e
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15650000b27002804e62cc0038003717000f98e5c5fae50000b2772ac000120ecab00004833b949cefb6bae5273beda3b94000120c077000050f
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15de813976fef7a04e5dbc07e813976f72ba04e5dbcfde813976fef5c002559dcab000956700009cb293cfd70009567575c002559c0772731567
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023545678663) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x331c81394e6200240018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5cab77ae575c7eb80772acaeb9477280038000), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023545678663) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 6184759217
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 6184799217
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ffd33f7cfdfff4ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 6187847237
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c700c00c00f0c3c0ccc
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2119tll c2119tlr
noncomputable def c2119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2119trl c2119trr
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119trl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trl.values = true := by
  decide +kernel
theorem c2119trr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trr.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2119trl c2119trr (by decide +kernel) c2119trl_closed c2119trr_closed
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 6187847277
noncomputable def c2120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c2120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff2ffc83f2ffc4c32f0cb3f2
noncomputable def c2120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2120tll c2120tlr
noncomputable def c2120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff8033f0cf3fe33fbcfe0ff8ffe
noncomputable def c2120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2120trl c2120trr
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2120t⟩
theorem c2120tll_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tll.values = true := by
  decide +kernel
theorem c2120tlr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tlr.values = true := by
  decide +kernel
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2120tll c2120tlr (by decide +kernel) c2120tll_closed c2120tlr_closed
theorem c2120trl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trl.values = true := by
  decide +kernel
theorem c2120trr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trr.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2120trl c2120trr (by decide +kernel) c2120trl_closed c2120trr_closed
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 6187847297
noncomputable def c2121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c2121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2121tll c2121tlr
noncomputable def c2121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2121trl c2121trr
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tll_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tll.values = true := by
  decide +kernel
theorem c2121tlr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tlr.values = true := by
  decide +kernel
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2121tll c2121tlr (by decide +kernel) c2121tll_closed c2121tlr_closed
theorem c2121trl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trl.values = true := by
  decide +kernel
theorem c2121trr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trr.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2121trl c2121trr (by decide +kernel) c2121trl_closed c2121trr_closed
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2122M : Machine 4 := unpackMachine4 6187847337
noncomputable def c2122tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4cb74945158f001d459a45f3000751a6917cc132dd0094563c0194c959a68b0065345669a2c0000000000c00000069a683004cb740009587001d400025f30
noncomputable def c2122tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x194cb00959a744cb75a69158f0001959a69a4c00001a69a699132dd4564563c4cb75645158f132dd6914563c4cb74959158f132dd59a4563c
noncomputable def c2122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337400904832572) c2122tlll c2122tllr
noncomputable def c2122tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1a0c51c0800076917e1514cb7400001c080000003147020000000031404000069a0c5016532d145669d194cb59159a746532da45669d000070097e151
noncomputable def c2122tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x132dd45158f6a6532da69a751932dd00958f6a4cb7494563da994cb45669d460000117e1647994cb00001d266532c959a751994cb59a69d46
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 637032734) c2122tlrl c2122tlrr
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 445075198155380) c2122tll c2122tlr
noncomputable def c2122trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65a45f4e18065359a44b7e0194da6912df800190097d3864cb75669a3da932dd69a68f6a4cb75a4563da932dd25668f6a4cb75159a3da8065300024b7e
noncomputable def c2122trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f2514515b0001da683505cb74f0002515b2dd3c0251456c01d469a68c0f1d4300000240c01d400000c0f00751669a303c00070000d417
noncomputable def c2122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201515570563331) c2122trll c2122trlr
noncomputable def c2122trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f4515916b2dd3da691456cb74f0095916b2dd3c945645acb74f4564515b2dd3d6451456cb74f6914515b2dd3c9591456cb74f59a4515b
noncomputable def c2122trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f69a6916b1d431669a45acb74f59a6916b1d431a69a45ac750c4566916b2dd3da45645ac750c2566916b2dd3c959a45acb74f4566916b
noncomputable def c2122trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201551424885099) c2122trrl c2122trrr
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201551089258843) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337401240457066) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x6917c025f69a69669a45668959a69159645645158945600959a69159a45159125645a45159145145125144025100025a6830000c0000), (unpackWindows 7 3 6 0x132dd0006401d40194d94cb0001c0000), c2122t⟩
theorem c2122tlll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlll.values = true := by
  decide +kernel
theorem c2122tllr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tllr.values = true := by
  decide +kernel
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337400904832572) c2122tlll c2122tllr (by decide +kernel) c2122tlll_closed c2122tllr_closed
theorem c2122tlrl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlrl.values = true := by
  decide +kernel
theorem c2122tlrr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlrr.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 637032734) c2122tlrl c2122tlrr (by decide +kernel) c2122tlrl_closed c2122tlrr_closed
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 445075198155380) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trll.values = true := by
  decide +kernel
theorem c2122trlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trlr.values = true := by
  decide +kernel
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201515570563331) c2122trll c2122trlr (by decide +kernel) c2122trll_closed c2122trlr_closed
theorem c2122trrl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trrl.values = true := by
  decide +kernel
theorem c2122trrr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trrr.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201551424885099) c2122trrl c2122trrr (by decide +kernel) c2122trrl_closed c2122trrr_closed
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201551089258843) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337401240457066) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 6187847477
noncomputable def c2123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2123tll c2123tlr
noncomputable def c2123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2123trl c2123trr
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tll_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tll.values = true := by
  decide +kernel
theorem c2123tlr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tlr.values = true := by
  decide +kernel
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2123tll c2123tlr (by decide +kernel) c2123tll_closed c2123tlr_closed
theorem c2123trl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trl.values = true := by
  decide +kernel
theorem c2123trr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trr.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2123trl c2123trr (by decide +kernel) c2123trl_closed c2123trr_closed
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 6187847537
noncomputable def c2124tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8d23000097dc000006596595c5d12c025565b0748c00025f7001744955964b001d200025f300000000000c0000006596430044b6c00095470001755965944
noncomputable def c2124tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e38025f84e4e8d20097e1318e348025f84c5230e0097e13900748025f84c478d20097e13138e3800097dc000000000c5010000196431404c8d20097e131
noncomputable def c2124tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215014652927856) c2124tlll c2124tllr
noncomputable def c2124tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e3897e18ce8748c25f8633a8d23097e18ce9230e25f8633a0000190c51c08000025f8571e0001c025f852512db000007020000000c51c09744b00001b26
noncomputable def c2124tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x238e325f8634a1e38c97e18d28c8e325f8634a3a38c97e18d28c3a325f8634a0001c97e18d2801e325f8634a48c8c97e18d28e3a325f8634a
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199661896506) c2124tlrl c2124tlrr
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199034814777) c2124tll c2124tlr
noncomputable def c2124trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d9643485c01d255964c0f007499659303c00070000d21748c700000240ce39c000009030005c025f4618b6c7000009031d2300000240c01d200000c0f
noncomputable def c2124trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc38e25564e6738e380255399c748c25564e6748c389559399d230e00954e6738e380000709cc38e00024e5738e380009395cc38e00954e67
noncomputable def c2124trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 620725853494311) c2124trll c2124trlr
noncomputable def c2124trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x32348000931fcc38e65964e6738e399659399c78d200024c7f38e395659399c748c65964e671d2315659399d230e55964e6730e395659399d230e65964e67
noncomputable def c2124trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x238e30097d2871e38c025f4a1cc8e30097d2873a38c025f4a1cc3a30097d2878e348000931fc01e30097d28748c8c025f4a1ce3a30097d287
noncomputable def c2124trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255988640926847) c2124trrl c2124trrr
noncomputable def c2124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199651274343) c2124trl c2124trr
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6395206454142) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x25f6596556592556402550002596430000c0000), (unpackWindows 24 3 6 0x8e38ce8e33238c78e338e8cc3a348c8c01e344b6c00178e348e8d23234878d20074805d138e38c38e48c3a348c1d231744b0001c0000), c2124t⟩
theorem c2124tlll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlll.values = true := by
  decide +kernel
theorem c2124tllr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tllr.values = true := by
  decide +kernel
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215014652927856) c2124tlll c2124tllr (by decide +kernel) c2124tlll_closed c2124tllr_closed
theorem c2124tlrl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlrl.values = true := by
  decide +kernel
theorem c2124tlrr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlrr.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199661896506) c2124tlrl c2124tlrr (by decide +kernel) c2124tlrl_closed c2124tlrr_closed
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199034814777) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124trll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trll.values = true := by
  decide +kernel
theorem c2124trlr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trlr.values = true := by
  decide +kernel
theorem c2124trl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 620725853494311) c2124trll c2124trlr (by decide +kernel) c2124trll_closed c2124trlr_closed
theorem c2124trrl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trrl.values = true := by
  decide +kernel
theorem c2124trrr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trrr.values = true := by
  decide +kernel
theorem c2124trr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255988640926847) c2124trrl c2124trrr (by decide +kernel) c2124trrl_closed c2124trrr_closed
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199651274343) c2124trl c2124trr (by decide +kernel) c2124trl_closed c2124trr_closed
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6395206454142) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 6187847577
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 6187847597
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 6191047217
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83fecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333ffbffe003f0cf
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 6197447217
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541804d6ea400000032810001778ca040760135ba93b140026b220c50009ac80000000060000056ef18001d80026aa32c50009ac8
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54329adf2c8003a6b7cb262a09adf2c807ca6b7cb200000194e080003c65382865804d6ea73960135ba9000e04d6ec400026b779e
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071058738089) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb14000249c0038003617000f778d85e0c5000092762a4000120c076000050f86729adf2cb39ca6b7cb23b14000120c07656ef50f
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7204d597d50c813565f3e7204d597e19c813565fce58002555d8a8013565f5418002555cf9600095578658002555c07c813565f
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014995056703) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072842898610) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9adc09ad6ef0013778c0018000), (unpackWindows 16 3 5 0xce730ce4f9caa1901f2c543396432c3e58a830076658a831476280038000), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071058738089) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014995056703) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072842898610) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 6200647217
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86729adf2c8ec826b7cb264329adf2c80005de5382000e04d6ec4000006538200009adde7a1960135ba900015bbca059060135ba9cb140026b20000000018001d80026aa20c50009ac80000000ca073960135ba9
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c813565f643204d597e19c813565fce58002555d90600095578658002555cec8013565fcb14000249c003d6ef6178314000249c076000050f3b14000120d8a90000483000e000d85c07626b783f
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546744061106) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x135b8135adde00240018000), (unpackWindows 12 3 5 0xce730ce590c9d90ce590cb190600eccb1506280038000), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546744061106) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 6203847217
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83fecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333ffbffe003f0cf
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 6207047217
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25060135ba93e5804d6ea400000032810000f48ca040760135ba93b140026b220c50009ac8000000006000005de918001d80026aa32c50009ac8
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e729adf2c952826b7cb201f29adf2ca50ca6b7cb200009194e0800026b779ece5804d6ea40038135bb100000194e08003a6b7cb2
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308009319337) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32c500009273b155bbe49c0038003617000ef48d85e0c5000092700015bbd20c076000050fce729adf2c8ec5000048362a4000120c0765de950f
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7204d597e50c813565f3e7204d597e19c813565fce58002555d528013565f9418002555cf9600095578658002555c07c813565f
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694673631295) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309793479858) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4d6e04d6b77dde90012f48c0018000), (unpackWindows 17 3 5 0x673986727ce650c80f962a4a943396432c3e592830076658a831476280038000), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308009319337) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694673631295) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309793479858) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 6210247217
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff200cf00f0fcb3f200c00f1c3c4ff2
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 7759047277
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3c3300ccfc000c0c300f0c3c033000c3030ccc03f0
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f2cfc4ff100cb0f133c73ccc3303cc03c43f1
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03030cc03cf380030c0c30e0338ff20fcb3f200383ce
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3c30f3c3c00f0f0cfc3303c0cf
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 7765447277
noncomputable def c2134tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f033fc0cf30303c0ccf030cc00f30000c0c030330c30f30
noncomputable def c2134tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33030c30c30330cc3030cc0cc0030c00c03030030c
noncomputable def c2134tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c2134tlll c2134tllr
noncomputable def c2134tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf1333c700f10c3c40cf130f30cfcc33c30c0cc3333000f1
noncomputable def c2134tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc80332c0cc80f32c00c80c320cfc43ff1000cb0c32
noncomputable def c2134tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2134tlrl c2134tlrr
noncomputable def c2134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c2134tll c2134tlr
noncomputable def c2134trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2c3fcb03f230fc833f2c33c8ccf2c03c8c0f2033c803f2
noncomputable def c2134trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f03ce03f3b0fcec033b0ccec303b030ec3c3803ce
noncomputable def c2134trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2134trll c2134trlr
noncomputable def c2134trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0f0cc3c300fcc03c3c0f0f30c33c30cc0c3f030c30c3fc3
noncomputable def c2134trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f3ccf3f33c33cfcc33cf0cf0fc3f3f0f0c33c3ccf
noncomputable def c2134trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c2134trrl c2134trrr
noncomputable def c2134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2134trl c2134trr
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c2134t⟩
theorem c2134tlll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlll.values = true := by
  decide +kernel
theorem c2134tllr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tllr.values = true := by
  decide +kernel
theorem c2134tll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c2134tlll c2134tllr (by decide +kernel) c2134tlll_closed c2134tllr_closed
theorem c2134tlrl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlrl.values = true := by
  decide +kernel
theorem c2134tlrr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlrr.values = true := by
  decide +kernel
theorem c2134tlr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2134tlrl c2134tlrr (by decide +kernel) c2134tlrl_closed c2134tlrr_closed
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c2134tll c2134tlr (by decide +kernel) c2134tll_closed c2134tlr_closed
theorem c2134trll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trll.values = true := by
  decide +kernel
theorem c2134trlr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trlr.values = true := by
  decide +kernel
theorem c2134trl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2134trll c2134trlr (by decide +kernel) c2134trll_closed c2134trlr_closed
theorem c2134trrl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trrl.values = true := by
  decide +kernel
theorem c2134trrr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trrr.values = true := by
  decide +kernel
theorem c2134trr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c2134trrl c2134trrr (by decide +kernel) c2134trrl_closed c2134trrr_closed
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2134trl c2134trr (by decide +kernel) c2134trl_closed c2134trr_closed
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 7768647277
noncomputable def c2135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c330cc303030ccc333f0003333000c3030c3c300c
noncomputable def c2135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c833233c4ff100c8f3103c433100c7031ccc70f1
noncomputable def c2135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2135tll c2135tlr
noncomputable def c2135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3ce0c380cec33b3f23fc8cf203cb0f20fc800e
noncomputable def c2135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf303fc0f3c0ccc33f0cf0f
noncomputable def c2135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2135trl c2135trr
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2135t⟩
theorem c2135tll_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tll.values = true := by
  decide +kernel
theorem c2135tlr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tlr.values = true := by
  decide +kernel
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2135tll c2135tlr (by decide +kernel) c2135tll_closed c2135tlr_closed
theorem c2135trl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135trl.values = true := by
  decide +kernel
theorem c2135trr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135trr.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2135trl c2135trr (by decide +kernel) c2135trl_closed c2135trr_closed
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 7775047277
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c300f133c43f000c303003c000c
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cc0303c83f20f38303
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 7797447277
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3fe03c83f2300c3f103c4cf10030030c0c03f00c30032
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 7800647277
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0ff80f20fc8c030fc40f133c400c00c30300c30032
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 7807047277
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c40320c300cc00c303000303cc
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0cc0f333cc0300f80fe0ff80c3
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 7810247277
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f100c8f0cc0c40f1303030c00c000cc03330c
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f0fcb3f203cb0f233c8ff2
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 7874247277
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c300f1c3c430c00c000cc03330c
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333f3f203cb0f20fc8ff2
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 7938247277
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f1c3c40320c3330c00c000cc030f0c
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333c0030fcb3f23fcb003
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 8130335277
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d3c300f1c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fc8c03303f0f20fcb032c3f403203cb3f2
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 8386255277
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0c03c70f1c03030c00c3c30003330c
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333f3f203cb0f20fc8ff2
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 8386263277
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c034f0c00c40f1c03030c00c3c30003330c
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f200c80f2c3c8ff2
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 8386279277
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303cc3303c83f2003cccd03c40cd003003030c3c300c30032
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 8386295277
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf03c83f230cc0f1333400c00c3c300c30032
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 8386303277
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb000ab740000000ca06dda80739e8b76a39ce7a2ddace739e80001ac42c700006b10b3c00000000602dd48000180000001c2c72dda80039e8
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f586d9002d3d61b66d6ece73d5500003d61b6400b0f586d905ba39cf556d6e8e73d55b5ba000f49416e8073d55b5ba01cf55416ece73d55
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98381610277) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb0f58ec2002d3d63b080006b0d38205ac0003aa800b0003ec2002d39eb1d416b4e7ac7505ac01eb1d400b0e7ac7505ac39eb1d40000065382
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bb39eab8c007cf5883705ba01eab8c16e8e7aae3000e3d620dc0078f58837b5ba000120c16e800050f000e000e05c003cf58837
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112252890) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953292917) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273d0e7a00f53d607ac4e731ce601cc0018000), (unpackWindows 5 3 5 0x5add05ba0b5800b0000), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98381610277) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112252890) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953292917) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 8386319277
noncomputable def c2149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29be8e739e000293c59b429be80039e0a6fa01ce78000059b0a1c000000006029b48000180000001c287000a0f166d0
noncomputable def c2149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa53739cf1d694d8073c75a53639cf1d694d8003c250028002a9b000a62caa6c0000000ca0400062cd7d1
noncomputable def c2149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2868717763040) c2149tll c2149tlr
noncomputable def c2149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800381700298b3770a94d80004830536000143c14a4f16daa000166bce0814a0000daa05283c5b6a800a0003dc2
noncomputable def c2149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52939e2dbc14a0078b6f052839e2dbe94d8e78edb05373c594dc003e2cd83fa53601e3b6e94dce78edb
noncomputable def c2149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89539044663) c2149trl c2149trr
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e073c00789e2c3c5a7398e7300e78b340018000), (unpackWindows 4 3 5 0xa5360a5000a0000), c2149t⟩
theorem c2149tll_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tll.values = true := by
  decide +kernel
theorem c2149tlr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tlr.values = true := by
  decide +kernel
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2868717763040) c2149tll c2149tlr (by decide +kernel) c2149tll_closed c2149tlr_closed
theorem c2149trl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trl.values = true := by
  decide +kernel
theorem c2149trr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trr.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89539044663) c2149trl c2149trr (by decide +kernel) c2149trl_closed c2149trr_closed
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 8386335277
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd3c33f0c03c7c0c0c3000c00c3c30c03330c
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffc8c33303c3f2cfc80f200cb032c3c8ff2
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 8386359277
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f730c3c300f1c030c0c00c3c30003030c
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f0fcb3f2c0c80f2c3c8ff2
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 8386383277
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0fc803203c8c3333f40f10fc400c00c3c300c303fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 8453447277
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3103c70f10c3330c00c000cc030f0c
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333cff2c3c83f2cfc8cce
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 8459847277
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3103c70f10c3330c00c000cc030f0c
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3fcb00ec3c83f2cfc8cce
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8469447277
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc8cce30cc0f100c830c00c000cf0c40f2
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8475847277
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32003c8f3f13ffc400323c0c400f1000c0000c00c30f0f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c33330fccc300f0cf383fce00c380f0e0c3383033
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 8479047277
noncomputable def c2157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32810024002a5b0009628a96c96d20000a0400917146c800000000600000007091c000146c24700095f146c8
noncomputable def c2157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a400036a800051af38294b6001709a5bedef7be196fa0016f865be80b7be196fa5bdef840000065382
noncomputable def c2157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103339977) c2157tll c2157tlr
noncomputable def c2157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800381794b77bdf1da52d800048304b6000143e52d80b7c7604a57c536a80090003dc200258a3770a52d96f7c76
noncomputable def c2157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a57be29bc12900b8a6f04a45be29be52d96f8ed304b77c514dc003e28d83f94b602e3b4e52ddef8ed3
noncomputable def c2157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80957490487) c2157trl c2157trr
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79749533098) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdf05be005c5ef72dee02def8a1714c51a00140018000), (unpackWindows 4 3 5 0x94b609480090000), c2157t⟩
theorem c2157tll_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tll.values = true := by
  decide +kernel
theorem c2157tlr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tlr.values = true := by
  decide +kernel
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103339977) c2157tll c2157tlr (by decide +kernel) c2157tll_closed c2157tlr_closed
theorem c2157trl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trl.values = true := by
  decide +kernel
theorem c2157trr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trr.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80957490487) c2157trl c2157trr (by decide +kernel) c2157trl_closed c2157trr_closed
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79749533098) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 8485447277
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4032fc33c3103c430ccc3300c00c000cf030f0c
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f8c33303cff2ffc83f203cb0f2cfc8cfe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 8491847277
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33303fcfef0f8cfe30cc0f200cbc32f0c4030003030c03c43f2
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 8495047277
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f100c8f0cf0c40f1303030c00c000cc03330c
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0fcfc8ff203cb0f20fc8cfe
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 8501447277
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c40f10fc430c00c03f000303cc
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe0fc80fe33f8c33
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 8507847277
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cccfe0ff8c0f03c80f100c830c00c000cf0c43f2
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 8514247277
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc8c33f0cc032f0c830c00c000c03c40f2
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 8712647277
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c00e03c83f230cc03103c430c00c000c0330032
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8770255277
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c0f20fc8c3303c40cd00c000c0c30032
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 8770335277
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4f0c03c70f1303030c00c000cc03330c
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 8869447277
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8f0c03c70f1303030c00c000cc03330c
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3fc80fec3c83f2cfcb0fe
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 7810271297
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc80f2c3c703103c400d3c3030ccc3300c00c000c3030031
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f030f0c3f03c003c00f3f233c83f23fc8c03
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 7810335297
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d03f40f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf030f0c3303cff2000c3f203cb0f2cfcb003
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 7810351297
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c803d30c80f100c7031c3c4f0c0c3330c3030030003300cf033f0c
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc30fc03030cc0f000cff2ffc83f233cbcf2cfcb003
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 7877447297
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c303c40300c303f2
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 7880647297
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203c70f100cb30c3c3300c00c000c0c30031
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0c3c30cc0f00380030fcb3f23fc8c03
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 7887047297
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4032c0c8f0c00c030ccc300f1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0c3333cc033fc800e000c0c3
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 7893447297
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c303c40300c303f2
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 7896647297
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2c3c703103c40323c3030ccc3300c00c000c3030031
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c0c3c30fc0fc00c00e000f3f233c83f23fc8c03
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 7925447297
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030c0fe0ff83c30fc80f10fc43f000c00f00c3003e
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 7928647297
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00f80c303c40300c303f2
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 8386255297
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c03c70f1303030c00c0c30003330c
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cf0f3333c0330fcb3f23fcb033
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 8386263297
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd03340f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cf0f3303cff200cc3f203cb0f2cfcb033
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 8386295297
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c003c7300c00c30330c0ccc33330000c3303000cc0300c
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc0f3033ccccf300fc8c033303340ccd3333400f3
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 8386311297
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0ccb0f1fc300f1033430ccc30c0c00c0c30f030f0c
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf303cf0f3f3ccff2ffc83f23ccbf32cfcb033
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 8386319297
noncomputable def c2182tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30cf0c03330cccc00c30000c03030cc0c03c30
noncomputable def c2182tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03f3c033f0ccfc03cf00c3c330f03c3c33cf0
noncomputable def c2182tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c2182tlll c2182tllr
noncomputable def c2182tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330ccf030030c0cc33300ccffc0fff00c0303c0c
noncomputable def c2182tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f10033733cccfc3330cccf3333fcc
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2182tlrl c2182tlrr
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2182tll c2182tlr
noncomputable def c2182trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd03f34cfcd0ff3433cd3333403cd30f3733cd
noncomputable def c2182trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf333303cccc333300cccc3300ccc3333
noncomputable def c2182trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2182trll c2182trlr
noncomputable def c2182trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0f30fcccff33003c0cf3cfccc00f3303ccccf3
noncomputable def c2182trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3c3ccf30f3c30cf03c3ccf0f3033ccccf
noncomputable def c2182trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c2182trrl c2182trrr
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2182t⟩
theorem c2182tlll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlll.values = true := by
  decide +kernel
theorem c2182tllr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tllr.values = true := by
  decide +kernel
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c2182tlll c2182tllr (by decide +kernel) c2182tlll_closed c2182tllr_closed
theorem c2182tlrl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlrl.values = true := by
  decide +kernel
theorem c2182tlrr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlrr.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2182tlrl c2182tlrr (by decide +kernel) c2182tlrl_closed c2182tlrr_closed
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trll.values = true := by
  decide +kernel
theorem c2182trlr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trlr.values = true := by
  decide +kernel
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2182trll c2182trlr (by decide +kernel) c2182trll_closed c2182trlr_closed
theorem c2182trrl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trrl.values = true := by
  decide +kernel
theorem c2182trrr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trrr.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c2182trrl c2182trrr (by decide +kernel) c2182trrl_closed c2182trrr_closed
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 8386335297
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333f0330fcb3f23fc80f3
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 8386359297
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f730c3c300f1c030c0c00c0c30003030c
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0f3303cccf00cf0330fcb3f23fc80f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 8386375297
noncomputable def c2185tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330cccc03c30000c03030cc0c33c30
noncomputable def c2185tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc00ff00ffc033f0cc3c33cf000fc333f0
noncomputable def c2185tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c2185tlll c2185tllr
noncomputable def c2185tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33330c03c30030ccc0303c0ccf030330c
noncomputable def c2185tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3333cc0ff333ccc0c33330cc0f33033cc
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c2185tlrl c2185tlrr
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2185tll c2185tlr
noncomputable def c2185trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff40cfd03fc400fd303f4ccfd
noncomputable def c2185trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc00f3303ccc33303fc8c033330cccf33
noncomputable def c2185trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2185trll c2185trlr
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf33f3c3ccf0c33ccccf30f3ccf0f3303cc30f33fcc03f330fcc0ff33003cc0cf
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2185t⟩
theorem c2185tlll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlll.values = true := by
  decide +kernel
theorem c2185tllr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tllr.values = true := by
  decide +kernel
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c2185tlll c2185tllr (by decide +kernel) c2185tlll_closed c2185tllr_closed
theorem c2185tlrl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlrl.values = true := by
  decide +kernel
theorem c2185tlrr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlrr.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c2185tlrl c2185tlrr (by decide +kernel) c2185tlrl_closed c2185tlrr_closed
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trll.values = true := by
  decide +kernel
theorem c2185trlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trlr.values = true := by
  decide +kernel
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2185trll c2185trlr (by decide +kernel) c2185trll_closed c2185trlr_closed
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 8386391297
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333f0330fcb3f23fc80f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2187M : Machine 4 := unpackMachine4 8386399297
noncomputable def c2187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fc300ccc333303c0c03c30000c03030cc0c33c30
noncomputable def c2187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0333ff00c033300ccc3c33cf00fcc33f303fcc333f0
noncomputable def c2187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c2187tlll c2187tllr
noncomputable def c2187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33330cc3c3303ccc0fc333f0c00c30330cccc3030cc
noncomputable def c2187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd033c400fd303f4ffccccf30f3cccff3000f1
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c2187tlrl c2187tlrr
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c2187tll c2187tlr
noncomputable def c2187trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccc03f2300cccc33cf3f4c3fd033f4ccfd0f3f4cffd
noncomputable def c2187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff330fcc33f3ccfccccf3003ccc0f3033cc03f3
noncomputable def c2187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c2187trll c2187trlr
noncomputable def c2187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033fc30f33c3fcf0f3303fcc0fcffccc00ff003cc30f
noncomputable def c2187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3c3ccf0c33ccccff333c03cf
noncomputable def c2187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2187trrl c2187trrr
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c2187t⟩
theorem c2187tlll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlll.values = true := by
  decide +kernel
theorem c2187tllr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tllr.values = true := by
  decide +kernel
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c2187tlll c2187tllr (by decide +kernel) c2187tlll_closed c2187tllr_closed
theorem c2187tlrl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlrl.values = true := by
  decide +kernel
theorem c2187tlrr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlrr.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c2187tlrl c2187tlrr (by decide +kernel) c2187tlrl_closed c2187tlrr_closed
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trll.values = true := by
  decide +kernel
theorem c2187trlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trlr.values = true := by
  decide +kernel
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c2187trll c2187trlr (by decide +kernel) c2187trll_closed c2187trlr_closed
theorem c2187trrl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trrl.values = true := by
  decide +kernel
theorem c2187trrr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trrr.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2187trrl c2187trrr (by decide +kernel) c2187trrl_closed c2187trrr_closed
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 8450319297
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3003cc0d00c030c03c43f2
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 8450375297
noncomputable def c2189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80f3003c0f100c030c0330c3d
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2189t⟩
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  decide +kernel
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 8450383297
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03ccffd0fc83f333f4c3d03f40f100c030c0fc43fd
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 8450399297
noncomputable def c2191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f203cc0cf03c4c3d00c03300c30f3d
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2191t⟩
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  decide +kernel
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 8517447297
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30383ce03cc0f133c430c00c303003303f2
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 8520647297
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3233cb0f1c0c40f130cb30c3c33c0c00c0c0c0c33f0c
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cf0f3f03cc0ec0ccff20fcb3f2ffcbc33
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 8527047297
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f130cbc323c33f0c00c030ccc300f1
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cf0f3333f0333fcbff2303bc33
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 8543047297
noncomputable def c2195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f3003c3f200c030c03c4c0e
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2195t⟩
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  decide +kernel
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 8565447297
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30f80f3003c0f100c030c03303f2
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 8575047297
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cf3e03cc0cf03c43f200c03300c30c3e
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 7759047377
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1cfc030c03c733000c30300cc30f0
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cc0300c83f20f38f03
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 7765447377
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73f00c3333000c30300cc30f0
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3ce3fc40320fc8c03
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 7768647377
noncomputable def c2200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c430c0cc40f1c3c33f000c3030ccc000c
noncomputable def c2200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0f38c0300c80f20fc8f03
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2200t⟩
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tl.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200tr.values = true := by
  decide +kernel
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 7775047377
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c73f00c300f103c30f000c3030ccc03f0
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c0cf03333c3ce3fc40320fc8c03
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 7797447377
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1cfc030c03c70f000c3030ccc03f0
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe3fc40320fc8c03
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 7800647377
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c430c03c70f000c3030ccc33f0
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fe3fc40320fc8c03
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 7807047377
noncomputable def c2204tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cc03030ccc330f0cfc033000c3030ccc000c
noncomputable def c2204tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332ffc403230c8cf1f3c73ccc3303cc03c4ff1
noncomputable def c2204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2204tll c2204tlr
noncomputable def c2204trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03fff8c03f00fc3e0ff803efcc83f230f8ffe
noncomputable def c2204trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3f0ffc3330fcc30f0c0cf
noncomputable def c2204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2204trl c2204trr
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tll_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tll.values = true := by
  decide +kernel
theorem c2204tlr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tlr.values = true := by
  decide +kernel
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2204tll c2204tlr (by decide +kernel) c2204tll_closed c2204tlr_closed
theorem c2204trl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204trl.values = true := by
  decide +kernel
theorem c2204trr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204trr.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2204trl c2204trr (by decide +kernel) c2204trl_closed c2204trr_closed
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 7813447377
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb33103c70f10c30f0c00c03303033031
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff20038f03
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 7816647377
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40320cc733103c4f0c00c4c0c00c000c0c33031
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03cf0ffc3cc033c0cff233c83f20038c0f
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 7823047377
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c80f10cc7331c3c4f0c00c4c0c00c000c0c33031
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f303fc0ffc3cc030c0c00e0fc8ff2000cf03
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 7829447377
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ccc40f1c3c4f0c00c0c0c0c33031
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff20038f03
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 7832647377
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2ccc40f1c3c4f0c00c4c0c00c000c0c33031
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f3c3ff0f300cf030fc8ff20038c0f
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 7835847377
noncomputable def c2210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ccc40f1c3c4f0c00c0c0c0c33031
noncomputable def c2210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff20038f03
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2210t⟩
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  decide +kernel
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 7839047377
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c80f10cc7331c3c4f0c00c4c0c00c000c0c33031
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03cf0ffc3cc033c0c00e0fc8ff2000cc0f
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 7855047377
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ccc40f1c3c4f0c00c0c0c0c33031
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff200f8f03
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 7861447377
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc403203c70f10fc4f0cc0c4c0c00c00f00c33331
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf300cf030fc8ff200fbc0f
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 7864647377
noncomputable def c2214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ccc40f1c3c4f0c00c0c0c0c33031
noncomputable def c2214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc030fc8ff200f8f03
noncomputable def c2214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2214tl c2214tr
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2214t⟩
theorem c2214tl_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tl.values = true := by
  decide +kernel
theorem c2214tr_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214tr.values = true := by
  decide +kernel
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2214tl c2214tr (by decide +kernel) c2214tl_closed c2214tr_closed
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 7867847377
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203cb33103c70f10c30f0c00c000c3033031
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0f3c3ff0f300cf030fc8ff200f8c0f
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 7874247377
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cbc0320c0cb303200c3000f1000c0c00cf0030c032
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cffc00c3303cc03f3003030c8c0f200fc8f003
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 7947847377
noncomputable def c2217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c430f1003c700f1cc3c7030c30c33c030000c0c03000c33c30c
noncomputable def c2217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2ff0c803f2c0fc83c32cf0c8cc32030cb0c32f30c8fc32
noncomputable def c2217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2217tll c2217tlr
noncomputable def c2217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cefcf3833ce30f3bc3ceccf3bc0ce00f3b00cec003800ce3033b03ce
noncomputable def c2217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf3030fc0c3c003f33033cc0c3003c000cc0030cc0ff303
noncomputable def c2217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2217trl c2217trr
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2217t⟩
theorem c2217tll_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tll.values = true := by
  decide +kernel
theorem c2217tlr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tlr.values = true := by
  decide +kernel
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2217tll c2217tlr (by decide +kernel) c2217tll_closed c2217tlr_closed
theorem c2217trl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217trl.values = true := by
  decide +kernel
theorem c2217trr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217trr.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2217trl c2217trr (by decide +kernel) c2217trl_closed c2217trr_closed
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 7951047377
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc830f1033c40c3200cc0030c000c0c030330c000f1
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c00cf0c33c0ccfc003f0c0f0cc0cc0c33330f030f
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 7957447377
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f200f383cf10c3c40cf1030c80f3000c30cc30000c0c03030cc000f1
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc333c3ccfc3c3f00cf0c33f000fc303cccc30fc0cc0c330f0f030f
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 7960647377
noncomputable def c2220tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56540422ba35252108ae8000ecab1d900750008ae8d4940422ba0ead5e0cac83ab48ab2b200003a0c71c00000000600000006c71c00017831c70ead22ac764
noncomputable def c2220tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf5bc2ea40038115ba90000c740a0400042f028100015bc0a075255588ae856555622ba35254188ae8d494c422ba15953108ae856550622ba00000003281
noncomputable def c2220tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483140532968) c2220tlll c2220tllr
noncomputable def c2220tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1563a0780005e1781e00017814e080000d8e38200010638e080755595be900000194e08eacb115ba93ab28456ea55a93115ba901d50656fa40003a05382
noncomputable def c2220tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d4c7434cc07542f0d33000f0bc185c003d6f061701d4000f4ccead000040f000e000d85c07522b7866000ecadf2a8ead22b7cca01d5563b3a8003b1d0617
noncomputable def c2220tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36403230) c2220tlrl c2220tlrr
noncomputable def c2220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488509295529) c2220tll c2220tlr
noncomputable def c2220trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01b14ec003ba0c53b565506574cf5255595d33565556574cf5253115d335654c4574cf5252115d33d49404574cd5950115d33565484574cf5254195d33
noncomputable def c2220trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab4042115e4ad210845792b4002115f2ad000845792b4042115cead558e9433ab5785e50d5a932ac53b56a48ab14eceaca2ac53b3ab2cab14ecead22b7943
noncomputable def c2220trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038140731) c2220trll c2220trlr
noncomputable def c2220trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92b48ab115f2ad22ac457cab4e83115e4ad5e0c457cab5783115e4ad5588457cab5562115e4ad418845792b4c42115f2ad3108457cab5062115e4ad3a0c457
noncomputable def c2220trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cc19565f01f3565597d5aca11565f56a4c45597d5acb11565f56a4045597d5ac811565fcab4cab115d5a942f065f56a55bc197d5a9211565f
noncomputable def c2220trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520393630807) c2220trrl c2220trrr
noncomputable def c2220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482447807575) c2220trl c2220trr
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31498112307) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0x456f785eacac195622a845408ad6f085e0c742ac732ac45597831d06006cab1106218842108021000200018000), (unpackWindows 8 3 5 0x3ab475655a92b2ad49403a80038000), c2220t⟩
theorem c2220tlll_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tlll.values = true := by
  decide +kernel
theorem c2220tllr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tllr.values = true := by
  decide +kernel
theorem c2220tll_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483140532968) c2220tlll c2220tllr (by decide +kernel) c2220tlll_closed c2220tllr_closed
theorem c2220tlrl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tlrl.values = true := by
  decide +kernel
theorem c2220tlrr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tlrr.values = true := by
  decide +kernel
theorem c2220tlr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36403230) c2220tlrl c2220tlrr (by decide +kernel) c2220tlrl_closed c2220tlrr_closed
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488509295529) c2220tll c2220tlr (by decide +kernel) c2220tll_closed c2220tlr_closed
theorem c2220trll_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trll.values = true := by
  decide +kernel
theorem c2220trlr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trlr.values = true := by
  decide +kernel
theorem c2220trl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038140731) c2220trll c2220trlr (by decide +kernel) c2220trll_closed c2220trlr_closed
theorem c2220trrl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trrl.values = true := by
  decide +kernel
theorem c2220trrr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trrr.values = true := by
  decide +kernel
theorem c2220trr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520393630807) c2220trrl c2220trrr (by decide +kernel) c2220trrl_closed c2220trrr_closed
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482447807575) c2220trl c2220trr (by decide +kernel) c2220trl_closed c2220trr_closed
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31498112307) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 7967047377
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f200f3830f1033c40c3200cc0030c000c0c030330c000f1
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf0f33f030f0033c30cf00f0f000f03c0cc0c33330f0c0f
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 7979847377
noncomputable def c2222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1fc3c430f1003c700f1cc3c7030c30c33c030000c0c03000c33c30c
noncomputable def c2222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcbc3f2ff0c803f2c0fc83c32cf0c8cc32030cb0c32f30c8fc32
noncomputable def c2222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2222tll c2222tlr
noncomputable def c2222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fefcff833fe30ffbc3feccffbf0fe00ffb30fefc0f830fe3c3fb03fe
noncomputable def c2222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf3030fc0c3c003f33033cc0ff003c000fc0030cc0ff303
noncomputable def c2222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2222trl c2222trr
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2222t⟩
theorem c2222tll_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tll.values = true := by
  decide +kernel
theorem c2222tlr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tlr.values = true := by
  decide +kernel
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2222tll c2222tlr (by decide +kernel) c2222tll_closed c2222tlr_closed
theorem c2222trl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trl.values = true := by
  decide +kernel
theorem c2222trr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222trr.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2222trl c2222trr (by decide +kernel) c2222trl_closed c2222trr_closed
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 7983047377
noncomputable def c2223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1cc30f0c00c30300c33f0c
noncomputable def c2223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3fcbff200f83f2c0c8c32f0cb3f2
noncomputable def c2223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2223tll c2223tlr
noncomputable def c2223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300cffef0f83fecffbffe
noncomputable def c2223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf003c30f333c0c3cc0cf03fc0f0c3
noncomputable def c2223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2223trl c2223trr
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2223t⟩
theorem c2223tll_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tll.values = true := by
  decide +kernel
theorem c2223tlr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tlr.values = true := by
  decide +kernel
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2223tll c2223tlr (by decide +kernel) c2223tll_closed c2223tlr_closed
theorem c2223trl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trl.values = true := by
  decide +kernel
theorem c2223trr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223trr.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2223trl c2223trr (by decide +kernel) c2223trl_closed c2223trr_closed
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 7989447377
noncomputable def c2224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300ff000c30c330000c0c030330c0cf30
noncomputable def c2224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c0ff200ff80c320c3c43cf103fc403f2
noncomputable def c2224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2224tll c2224tlr
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cfc3f3c3ccf0c33f0ccfc0f3f0f0fc303f030f33f0cc0c33330cc3c3c003f00cf
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2224t⟩
theorem c2224tll_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tll.values = true := by
  decide +kernel
theorem c2224tlr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tlr.values = true := by
  decide +kernel
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2224tll c2224tlr (by decide +kernel) c2224tll_closed c2224tlr_closed
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 7992647377
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c0ff200ff80c320f3c40ff100fc800f100c300f0c30cc00030300c0cc3033cc030f1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cfc3f3c3ccf0c33f0ccfc0f3f0f0fc303f030f33f0cc0c33330cc3c3c003f00cf
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 7995847377
noncomputable def c2226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f0ccc30f0c03c7c0cc030c0cccc0030c0c0330003030c
noncomputable def c2226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ec0f8c3effcb3f23fc803ef3cb0f233cbc32c0c8c3203c83f2
noncomputable def c2226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2226tll c2226tlr
noncomputable def c2226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cc0cf03f00f003300c303fffb3fe3ffbcfec3f8cfe0ff8003
noncomputable def c2226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333ff0f033fccf0c3cc0ff03f3c3c30c3c3003cf0f
noncomputable def c2226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2226trl c2226trr
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2226t⟩
theorem c2226tll_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tll.values = true := by
  decide +kernel
theorem c2226tlr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tlr.values = true := by
  decide +kernel
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2226tll c2226tlr (by decide +kernel) c2226tll_closed c2226tlr_closed
theorem c2226trl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226trl.values = true := by
  decide +kernel
theorem c2226trr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226trr.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2226trl c2226trr (by decide +kernel) c2226trl_closed c2226trr_closed
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 7999047377
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff83303030c80cf10f3c403f2003c40f3000c30cc30000c0c03030cc030f1
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf00f3c30cfc3c3f00cfc333f000fc303cc3c33030cccc303f0f030f
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 8386263377
noncomputable def c2228tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4c30c00c33030cf0c30c00c00033000c3c3c000303c0c3f030fc3c3c00c
noncomputable def c2228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80032c00c8f3cd0cf3733cdfcf34f0cd0c33730cd30337000d30037c00df0337f0cd
noncomputable def c2228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2228tll c2228tlr
noncomputable def c2228trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cb00f2303cbfc32cf0c8fc32003cbcc32c30c8cc32fc0c83032cc0c8f032030c83c32
noncomputable def c2228trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfcc03c30cffcccf33333cccc300ffc0cf30333c0cfc3f2c0fc8c3f20c0cc3333
noncomputable def c2228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2228trl c2228trr
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2228t⟩
theorem c2228tll_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tll.values = true := by
  decide +kernel
theorem c2228tlr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tlr.values = true := by
  decide +kernel
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2228tll c2228tlr (by decide +kernel) c2228tll_closed c2228tlr_closed
theorem c2228trl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228trl.values = true := by
  decide +kernel
theorem c2228trr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228trr.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2228trl c2228trr (by decide +kernel) c2228trl_closed c2228trr_closed
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 8386279377
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430c03c40cd3cc3f3000c0c30f0c3cf0
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c30fcc3f0cf3ccc00f00c83f230cf00f
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 8386295377
noncomputable def c2230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf0fc8fcd00c8c3303c7ff00c33f3000c3c30f3c0ccd
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2230t⟩
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  decide +kernel
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 8386303377
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3430c00c40f1f3c3ff000c3c30fcc000c
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0fc8c333f3403203c8f33
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 8386319377
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333cc3300c83f23cccccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 8386383377
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc430c03c7cf000c3c30fcc3ff0
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c3f20ff4ffd00c8c33
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 8386399377
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff00c33f3000c3c300cc3cf0
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cc333ff40320fc8f33
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8459847377
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f1c03c4f0f130c33c30c000c0030cc0c30f031
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc320f0cb3c323f0c8cc32c00c80c32c30cbcc32
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3bc0ce0c33b30cec0038c00ec0fc8c3f2f0fc8c0ce
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf3cccff3330c33c33333cf3bf3ce0c0cf3333
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 8469447377
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf3f383f23338c33ffc40f1f3c7c3100c030cfcc4032
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 8475847377
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333cfce0c38cce30cc032f3c7ff1fcc40300c33c3103c43f2
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 8479047377
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333cc333338fce3ccc032f3c7ff1fcc40300c33c3103c43f2
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 8491847377
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cffc0cc3333fc3fbf03e3c3f833fe030c8f0f1fc0cbf031000c0030c003c403f2
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 8495047377
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32fcc40f1f3c4f0c00c0c0c0c33c31
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333cc3300f8cfe3ff8f33
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 8507847377
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333cffe33f83fe30cc032f3c7ff1fcc40300c33c3103c43f2
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 8511047377
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c3100c03300c33f31
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cc330fc8cfe3ff8f33
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 8520647377
noncomputable def c2243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313c33f0c00c7c0c00c000c303030c
noncomputable def c2243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203c8032ccc40f1c3c7c32
noncomputable def c2243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2243tll c2243tlr
noncomputable def c2243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f03bf0e30cc00e0fc8ff2ffc8c0e
noncomputable def c2243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333fc0ffccfcf3303cf0f
noncomputable def c2243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2243trl c2243trr
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2243t⟩
theorem c2243tll_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tll.values = true := by
  decide +kernel
theorem c2243tlr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlr.values = true := by
  decide +kernel
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2243tll c2243tlr (by decide +kernel) c2243tll_closed c2243tlr_closed
theorem c2243trl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trl.values = true := by
  decide +kernel
theorem c2243trr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trr.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2243trl c2243trr (by decide +kernel) c2243trl_closed c2243trr_closed
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 8527047377
noncomputable def c2244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbf0c03c70f10c3330c00c0c0cf030f0c
noncomputable def c2244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcbf3230cbc323cc8cf2
noncomputable def c2244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2244tll c2244tlr
noncomputable def c2244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33f038f0e003b00e303bf0e
noncomputable def c2244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f333f0f3ccccf33fccfcf3
noncomputable def c2244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2244trl c2244trr
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244tll_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tll.values = true := by
  decide +kernel
theorem c2244tlr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tlr.values = true := by
  decide +kernel
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2244tll c2244tlr (by decide +kernel) c2244tll_closed c2244tlr_closed
theorem c2244trl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244trl.values = true := by
  decide +kernel
theorem c2244trr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244trr.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2244trl c2244trr (by decide +kernel) c2244trl_closed c2244trr_closed
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 8533447377
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8032f0cbf32f03030c00c000c30300f1
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333ff33f3cfc0f30cfc33303bc0efc38f33
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 8543047377
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800efccbc323ccbcf200c830c03c4c0c00c000cf030c32
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333cc0ff3cc00ff03fc333ccc033f03bf0e30cff33
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 8565447377
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333f0c0330cccf03030c00c00f03030f0c
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf32f3c83f200cbc32ff300f10fc4332
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfffe30cfc333cfbf3e30fbc3e0cfbcfe
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0f33cfcf33fcff0f
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 8575047377
noncomputable def c2248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803efcc8032f0cbcf2fc3030c3c30c0c00c0330f0300f1
noncomputable def c2248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcf3f03c0cffccfc333ccff3ef0f8f3e30cc0f3
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  decide +kernel
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 8597447377
noncomputable def c2249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03c40320fcbc0c00c000c303030c
noncomputable def c2249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff3cfc0ffc3cf33f038c33f0cff33
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  decide +kernel
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 8607047377
noncomputable def c2250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef0380320fc800ef03030c00c000c30300f1
noncomputable def c2250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ffccfcf330cfc333ccc00f
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2250t⟩
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  decide +kernel
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 8629447377
noncomputable def c2251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f0cfc33c0c00c00f0303030c
noncomputable def c2251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f200f8032f3300f10fc4332
noncomputable def c2251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2251tll c2251tlr
noncomputable def c2251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fcccc330cf8f3efcfbc33
noncomputable def c2251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f3fcfff3f03cccf
noncomputable def c2251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2251trl c2251trr
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2251t⟩
theorem c2251tll_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tll.values = true := by
  decide +kernel
theorem c2251tlr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tlr.values = true := by
  decide +kernel
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2251tll c2251tlr (by decide +kernel) c2251tll_closed c2251tlr_closed
theorem c2251trl_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trl.values = true := by
  decide +kernel
theorem c2251trr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251trr.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2251trl c2251trr (by decide +kernel) c2251trl_closed c2251trr_closed
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 8639047377
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8032fc300f10fcbc0c0c3000c00c03303030f0c
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033c0f3f3ccf3330cfc33fcccc0f
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 7877447397
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4ae53824378e86eaa400000653820001095ca04086c36e8640000000ca050de0003aa96f15b7437200003a12ba06f143743720000006e81c00000000601bc5000018000012bba070086806e864
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x10dcba1b757021b095f8ed0dc80037570011b7424dc003c257717001037424dc0868003e3b0001774100c086c375cf20000374100d0de3a1255e001001b9b080044aee6c2021a01d73c80038003717
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1159104300302) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d0dc2577425b7406e8436e95dc01b80018000), (unpackWindows 4 3 5 0x437804340040000), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 2) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1159104300302) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 7880647397
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c30c3cc03f30033003830030300cc0f2300c80332c00c4003030030030c003c403f2
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 7883847397
noncomputable def c2255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fcb0332300c8033230cc800f1c03c7030c000c0030c30c330032
noncomputable def c2255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cfcf00c30c3cc30f0c033300f30033003830030300c3c03
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2255t⟩
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  decide +kernel
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 7887047397
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f2c0fcb0332300c8033230cc800f1c03c7030c000c0030c30c300032
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c30c30f00f3c03cc30c0c03c300c30033003b0003cc00ccc03
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 7896647397
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc733310f0c73c3100cc4030c0c0c40c0c000c0c00c330333031
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f230038c0f2033c8ccf2330c80332000c8c032030c8c332
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03cf00c3003cc00c0c0303338ccce30c3800ce303380003
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3c0f0cc3f330f0f30f3cc3ccc0c30c3cc30f300f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 7899847397
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0300c30c3cc00c03f230038f003cc0cbc0320c0c800f1000c0030c300c80332
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 7903047397
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c30cf0c00f30030300c033200fc800f1000c0030c300c8c00e
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 2) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 7915847397
noncomputable def c2260t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c30cf3c00cc03ecc00c0c0300ccbc032cc0c800f1000c0030c300c803f2
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2260t⟩
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  decide +kernel
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 7919047397
noncomputable def c2261t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c33cc03ecc00c0c03300c80332000c0030c003c403f2
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2261t⟩
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  decide +kernel
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 7928647397
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc80ff20ffc4033203cc830f10cfc40f0c000c0030c003c40ff1
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0cf0c3fc30c33ccffe0300cc3fe303f803fe03ff830c3
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 7931847397
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33c30c3300f80c030003c03320c3c8030c000c0300c003c403f2
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 7935047397
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf300f80c030c30c0332000c0030c003c403f2
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 2) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 8235847397
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803efccbc323ccbcf200c830c03c4c0c00c000cf030c32
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3cccf303fcc3003fc0f3c0cc03f00ff3ef0f8f3e000ff03
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 8386311397
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33ccc0f0fc80cd0cc8033fc33c0c0c30f3000c0c3000300f1
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 8459847397
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3331cccc43031cc0c4f03100c33030c000c0000cc0030c30c
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xec003803f2c0fc8c3f2c00c800f2003c700f1000cb00f2
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce0f33830ce0333b0cce0033b00ce00c3b030e30c38c0ce
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3c330c03c30cf030cf0c33c00ccc0330c0cccc33
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 8491847397
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c803f23c0c83331003c7f0320c0c7f00c00c30300c000c0000c3c033f031
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc03c30cf0c03c0c330003cf00f000cff0fe033f800fefc0f8333e3c3fbf033
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 8517447397
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc3030c3033c0ccc333f0003333000c3030c3c300c
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32ffc4c32f0c8cf1f3c73ccc3303cc03c4ff1
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2269tll c2269tlr
noncomputable def c2269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cffce0f38fce00cfc0efc38ff2f3c83f2ffcbcce
noncomputable def c2269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c00f303fcf33ccff33ffcfc0f
noncomputable def c2269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2269trl c2269trr
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269trl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269trl.values = true := by
  decide +kernel
theorem c2269trr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269trr.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2269trl c2269trr (by decide +kernel) c2269trl_closed c2269trr_closed
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 8520647397
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fcc8c3203c70f1f0cb0313c33f0cf0300300030c0c0c33331
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffc3cccf303fcf3003fc0ff0cff0e00cfff20fc8ff2f03bf33
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
