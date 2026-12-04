import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def c298M : Machine 4 := unpackMachine4 11013997207
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f03ccc0f0f000f0000003c00000c03c0c0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343cf100334ff313c0c40c313ccc430f1
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c83f32fc3cbf0323cf34ffcd0c0c83332
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c03330cc3cf30efffc8f00e03038ff0e
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 12293997207
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c4fc310c0c7cfc0000c4f031f3303cf00f0303cc0000003c000f0c03c3c0
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff34ffcd0cf343ccd3f334f3cd0c3343cf100334ff313ccc43f310c3c4f0cd
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c8f3f2fc3cbff323c3c8fcf2fcccbfc323ccc83c323c0cbf0323f0c8ff32
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c3f0f00c3c03330303c330f000ccf30e3fc38f00e3ffcbfff23f0380c33
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 14853997207
noncomputable def c300tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0f3c003f00f0303c30000003c000f30003300
noncomputable def c300tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff00f3c0f3f03c3c0f33003cc03f30033c0
noncomputable def c300tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c300tlll c300tllr
noncomputable def c300tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff310ccc4f3310fcc43c31000c430313c0c4fc31
noncomputable def c300tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3343f0d00334330d0f3c40c0d00c340f0d
noncomputable def c300tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c300tlrl c300tlrr
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65472) c300tll c300tlr
noncomputable def c300trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323ff3430323c0c8f3cd0f334fccd0cf343fcd
noncomputable def c300trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbf3323f0cbfc323ccc8ff32
noncomputable def c300trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c300trll c300trlr
noncomputable def c300trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38f00e3f038fff2ff3c8f3f2fcfcbfff2
noncomputable def c300trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc0c3f000cc0c3300ccc033f
noncomputable def c300trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c300trrl c300trrr
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c300t⟩
theorem c300tlll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlll.values = true := by
  decide +kernel
theorem c300tllr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tllr.values = true := by
  decide +kernel
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c300tlll c300tllr (by decide +kernel) c300tlll_closed c300tllr_closed
theorem c300tlrl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlrl.values = true := by
  decide +kernel
theorem c300tlrr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlrr.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c300tlrl c300tlrr (by decide +kernel) c300tlrl_closed c300tlrr_closed
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65472) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trll.values = true := by
  decide +kernel
theorem c300trlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trlr.values = true := by
  decide +kernel
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c300trll c300trlr (by decide +kernel) c300trll_closed c300trlr_closed
theorem c300trrl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trrl.values = true := by
  decide +kernel
theorem c300trrr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trrr.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c300trrl c300trrr (by decide +kernel) c300trrl_closed c300trrr_closed
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 16133997207
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cf1f3c4c31000300000c7c31
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc0ef334c32f0c8333
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 18693997207
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30cbc0d0334ccd30c7c31000300000c4cf1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f03bc330cccc3f
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 22533997207
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334f0cd0c3c4f3313fcc43cf1000c7c3c0f3f03c0c000003c000f3300f031
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f3fc38f00e3cc380333fcfcbf0f2ff3c830323cf34ffcdfc0cbfff2
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 25093997207
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c4fc31f0f03cfc0000c7cf00f0303cc0000003c000f0c03ccc0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf334fccd0033430cd3c3343c0d0cc343cf13fcc430f10c0343f0d
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc8f00efc3cbfcf2fcfcbfc32fcccbf0323ff3430320f0cbff32
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc0cff030fc033f0ccfc0cf300fcc03333cc38ff0e003cc003f
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 777197207
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc33330cbc0ecccfcf10337031000003133c70cd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 780397207
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c0c8c32f03bcf1000003133c40cd
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2063597207
noncomputable def c307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c331f00c7303100cc700c0000030000003000031
noncomputable def c307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cd0c33730cd00f3400cdfc3c433f1fcfc7c0cd
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c307tll c307tlr
noncomputable def c307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033fc038f0cefc33b30f2cc0c8f0320c3c8f00e
noncomputable def c307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c3fc00f00c3cff333cccff33303ccfff33
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c307t⟩
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tll.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tlr.values = true := by
  decide +kernel
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 2) c307trl.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307trr.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 2) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 8463597207
noncomputable def c308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c4ff00000c4fc0000000f00003000f300
noncomputable def c308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc73cf1ccfc730f1cccc73f310c3c43cf1
noncomputable def c308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c308tlll c308tllr
noncomputable def c308tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33400cd0c337330dcc0343c0dcf0373f0d
noncomputable def c308tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c830323c0c83fcdcf33433cdccf373fcd
noncomputable def c308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c308tlrl c308tlrr
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c308tll c308tlr
noncomputable def c308trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f038fff23c038fcf23ccc8ff323c3c8f3f2
noncomputable def c308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc033f30ccf3ce3fc38f0ce3f338ffce
noncomputable def c308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c308trll c308trlr
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fcccff0f3fcf0ff0c3c0f0ff033fcc0f0003fc00ff0fcfcf33f03cfccf3f3fcc030f
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c308t⟩
theorem c308tlll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlll.values = true := by
  decide +kernel
theorem c308tllr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tllr.values = true := by
  decide +kernel
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c308tlll c308tllr (by decide +kernel) c308tlll_closed c308tllr_closed
theorem c308tlrl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrl.values = true := by
  decide +kernel
theorem c308tlrr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlrr.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c308tlrl c308tlrr (by decide +kernel) c308tlrl_closed c308tlrr_closed
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trll_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trll.values = true := by
  decide +kernel
theorem c308trlr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trlr.values = true := by
  decide +kernel
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c308trll c308trlr (by decide +kernel) c308trll_closed c308trlr_closed
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 2) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 14863597207
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2281003308421a27448000281025f05c21a00979d70868025eb5c21a000cae108680032b82e0c000cad6b830003305ae0c133c80eb8300000000040274c8007830003275ae0c000cc20b830
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x133b80f09e9000105c35940004210d65026675c3594004c20b64d4ce803c35940002d70d65001305ad9340049d6b64d0012b5ad934004ae10d3d0000002d854004800b9b14cee03ad934004ae0b64d
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2698447451669) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x999d705c20266b82d708099c20b5c20266b5ad70809980eb5c2026675ad708099c16b5c2026600028ba8928000382000a0001628004ae109e90012b5c27a4004c1709e9001308427a677980075c2
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x266786af4c0999d6ccdf0001086b29c0002d6cca7000105b329c004ae1a7cf0001086920c000016c4830000b86920c099c2105c2026705c1708099ae105c24ce8000120d33a00ecca7
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41252488642) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1238829545) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1084170841705ae075c0078420b5c1705ad6b59d6b01d6002c0038000), (unpackWindows 6 3 5 0x133ba67402673a240048000), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2698447451669) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41252488642) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1238829545) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 21263597207
noncomputable def c310tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330313cf00ffc0000c40cc00000000c03c300fcc0
noncomputable def c310tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f10f3c73cf10cfc430f100cc73331cfcc730f1
noncomputable def c310tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c310tlll c310tllr
noncomputable def c310tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0fc373f0d00334330dcffc7300dcf037330d
noncomputable def c310tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320ff373fcd0c0c833cd0f3373ccd00f3733cd
noncomputable def c310tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c310tlrl c310tlrr
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c310tll c310tlr
noncomputable def c310trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff20f3c8fcf23cfc830f23f0c8f3323fcc8f0f2
noncomputable def c310trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc333cf38ffcef00ccf0ce3f038f30e3fc38fcce
noncomputable def c310trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c310trll c310trlr
noncomputable def c310trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff0fcfcff3f00ffc0f3f0ccc0f33f3ccfccf3
noncomputable def c310trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3f00cffc33f03cffc0ff
noncomputable def c310trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248895) c310trrl c310trrr
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c310t⟩
theorem c310tlll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlll.values = true := by
  decide +kernel
theorem c310tllr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tllr.values = true := by
  decide +kernel
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c310tlll c310tllr (by decide +kernel) c310tlll_closed c310tllr_closed
theorem c310tlrl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlrl.values = true := by
  decide +kernel
theorem c310tlrr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlrr.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c310tlrl c310tlrr (by decide +kernel) c310tlrl_closed c310tlrr_closed
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trll.values = true := by
  decide +kernel
theorem c310trlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trlr.values = true := by
  decide +kernel
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c310trll c310trlr (by decide +kernel) c310trll_closed c310trlr_closed
theorem c310trrl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trrl.values = true := by
  decide +kernel
theorem c310trrr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trrr.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248895) c310trrl c310trrr (by decide +kernel) c310trrl_closed c310trrr_closed
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 789997247
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f03b0cd30c8333f3c703133c7c0c0000c0c00c40cd
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 789997267
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c0c8c32f038cf10000c0c00c40cd
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 789997327
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330334c32f038031000000c3030cf1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 789997367
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330c800ef038cf10000c0c00c40cd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 789997527
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33433133c4ff13cf00fc00003c030f0031
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fc3bcceff38ff230c8f3233cbc0e
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 789997547
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc32f038cf10000c3c00c40cd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 789997567
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383333ccbc0efc38cf10334c3c000030000c4c32
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 8473197207
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cbc0e0cccc0d000003133c40cd
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 21273197207
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d3c340cd0cc4cf100000c000c4ff1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33bfce0ccfc0e3cc8cf23fcbf0e
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 796397207
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0cccc320038c0e33c40cd000003103c4032
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 3365997207
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334c0df0340cdc0c4cf10003c0000c7cf1
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cf33f0f8333cccff33
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 4645997207
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c4c0df0340f10003c0000c4cf1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc3ec0c8c3230f8333
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 5925997207
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f8c32f0c8ccd03370cdf334c0d33c7cf1c0c4000f00003130c7c0d
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f00f303c30fc3cff3303cf333c0cc3333ccc00f
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 9765997207
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c7fcc0000c7f30000003f000ff003f0c0
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334fc0d3cc34000d0f0c430f10f3c4f00d
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c324tll c324tlr
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c300f0f03c00333f0f8f33e00cccf3323f0c833323c0c80ccd0f33430320f0c8f03e
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11045997207
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c0ff303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f034300d3c0343c0d0c3c43cf10c0c43c31003c4000d
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332000f80c320f0c8fc32000c830320033430cd0f334f032
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c000f0c03c3c0f3ccf800333c0f83c3e3f0f80333
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 12325997207
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf343fcd3c03400cd0c33433310fcc4003100003f0000c0c430f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f00ccc000f0c03cf03e000ccf3f23c0c8f0f23ffc80c33
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 14885997207
noncomputable def c327tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc433c00ff03f0000000030003c00030c0
noncomputable def c327tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c34f00d00c34000d0ccc43f310c3c4300d
noncomputable def c327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c327tll c327tlr
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc303f00cfc0333000cc0c33000fcfff23c3c8f3f20c0c830cd0cf343fcd3c0c8f03e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c327t⟩
theorem c327tll_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tll.values = true := by
  decide +kernel
theorem c327tlr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tlr.values = true := by
  decide +kernel
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c327tll c327tlr (by decide +kernel) c327tll_closed c327tlr_closed
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 2) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16165997207
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337cf13037c0d30c7c310003c0000c4cf1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ccc03f30cbc32f0f8c3f
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18725997207
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320334ccdf334cf130340310003c00f0c7c0d
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33cfcf330cfc330ccc03f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 22565997207
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3334f0d3037c0dfc3403103c7f000003c00f300cf1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfcf3efcf8c3e30c8f32f0f8333
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 25125997207
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd0c334fc0d3c0343c0d0cc3400310c3c7fc0000003f000fcc00300d
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff000fc303f030fc00f3033ccfc3e0f0c8f03e00ccc03f3
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 14895597207
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3308421a27548000281025e78421a000c9e10868025f08421a000c9e0b8300033082e0c000cad6b8300000000040275c8007830003305ae0c133b80f0868
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb5c35940004170d650013082d9340999e10d5d4cea03c3594004ad6b64d001305ad934004800b9b19d52001d854000000b615001308434f40049e0b64d
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x267082d70809980f05c20266b5ad708099c16b5c20266782d70aa928000382000a00016280049e109e90012b5c27a4004c1709e9001308427a40998000aae
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c21a7cf0266786af5c0002d6cca7000105b329c000421aca70000b86920c000421a4830267084170933a8000483000005b120d33a80ecca7
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41236366786) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69274981) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x842078420b82d7001e1082cf05c16b5ad6002c0038000), (unpackWindows 5 3 5 0x267502673aa40048000), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41236366786) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69274981) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 821997227
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc3ec334c320ccfcf1c0c4cf1f330000c030ccc00c40cd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 821997327
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e0cccc323ccbc3e00c4cf1000030c33300cd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 821997367
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34cf13fc40cd3f3003100000c03330331
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcfbcfefffbc3e3cc8cf23fc833e
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 821997467
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc32f0f8cf10000cfc00c40cd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 821997527
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c433133c43fc00003c033f0ffc
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfefff8ff20f34c3233cbc3e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 821997547
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0ccfc3e0f34c32f3f8cf13fc4ffc0000cfc00c40cd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 821997567
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc4cf13fc4ffc00003c033f0031
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3fefffbc3e30c8cf23fcbcfe
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 8505197207
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cf32f0fbf3e0334ccd000003133c4c32
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 21305197207
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd0cc4cf100000c000c4ff1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fbffe0ccfc3e3cc8cf23fcbf3e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 828397207
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333ffbffef3fbc3e33f83fe30c8ff10334cf100000310fc43f2
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 2178797247
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c31c3333cc00c43c0cf000c00003000c30300c
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3337ccd0f3400d0334f310cc7331fcc70cd
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333c0ccc33f0ccff2ffc8cf230cbc32f3c8033
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfcc3cf0ffc3fff3f03fcf3fccccf33fcc30f
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2178797367
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3333c0c03330c03030c00003000cc003c0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfcc40cd333433100c4c31f0c4f31
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc323f37fcd30c8f32
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 2178797447
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c31c3f33fc00c43c0cf000c00003000c30303c
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf370cd3337ccdfcc4c0d0cc73313cc40cd
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf30ccf3333ccfcf23fcbc32ff34c3233cbff2
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0fc03fc0f3fcfff3003c30f
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 2178797567
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fccf0303cc3f30c0000300003003c0
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3334f3130c7c310cc7f31
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbc323f37fcd30c8cf2
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 3458797207
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f03ff33ccccf3333cf0cd30cb03100000310334333
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 4773997207
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c4c0df0340f10003c0000c4cf1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cc00f303fc3ec0c8c3230f8333
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 8578797247
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c3370310337c0c0000c0c00c4c32
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 8578797447
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc4f0313f0c43331030f03c3c000000c000c0f00031
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c83fcd3ff3430323f33433cd3fcc400cd3c334f3cd
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcbfcf23cfcbf3f23c3cbf0f2ff0cbf332ffcc8fcf2
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf30f03c3c3f0f3c03cfc0f00ccc30f30f3cc330f
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 8578797547
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0cd0000c3c00c4c32
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 11141997207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc8c3233340f10334fcd30c73c000c73000003000c300f31
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf0c3cff3f03ff0f0cccc0e3c3bcf23ccbf32ffc8cf3
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 11173997207
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff03c33330c8c3e33ccc0d03340310003c0003c4032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14978797207
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0df0340310000c00f00000d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33300ccc33f0cccf3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 16261997207
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c7cf10334c31000300000c7c31
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc33330cbc32f038cf3
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 16293997207
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3337cf13037c0d30c7c310003c0000c4cf1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ccccf330cbc32f0f803f
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 21378797547
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fc0cd0f34ffc0000cfc00c4c32
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 22661997207
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233340f10334fcd30c73c000c73000003000c300f31
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f3fcfc3ffcfcf0e0ccfff2fccbcf23038cf3
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 22693997207
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d3c340cdf3000310003c00fc000f1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00ffc3f0cfc3333cc8c3e3cf8cf3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 2373997207
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cc0e3fcbff23c3bf3233cbc323f34c323ccbcf2
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 8773997207
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 10053997207
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 11333997207
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fff23038f0e3ccbf3200c8c32f0cbcf2
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 12613997207
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3cc0e3c38033fccbcf230cbc323ccbff2
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 15173997207
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d0334f3100c4c3103c4cc0cf033000003000c300fc0
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f3038f0e00cff32f3cbc323f34c323ccbff2
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 17733997207
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3cc40f103373c000c73000003000c300c31
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33fffc8c0e3c38cf2f3c8f3230cbc32fcc8ff2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 19013997207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd3cc40f103373c000c73000003000c300c31
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc33f3c3833333cfcf2ffc8f3230cbc32fcc8c0e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 21573997207
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3334f3130c433103c70c0cf0330000030000300031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcc0e3fcbff23c3bf3233cbc323f34c323ccbcf2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 22853997207
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334c313cc40f1c3033c00003000cc00031
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0e3c38333fccbcf230cbc323ccbff2
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 1097197207
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd333c400cd30334c0f1000000031300c40cf1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccc03330cccc330e0c0cb3032cc03b330e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8783597207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc00f00ccc330e3c338c0f30033433f10c034003100000f000033c43032
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15183597207
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf100c703103c7f003303c000000c003c03cc0
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdcc34f0dfc34c0df03400d3fc7ff1c03430d
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cfc0e3c38f32f334c32303bf0e
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fc33fccfc03fc0fff33ccccf33c3ccc3f
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 21583597207
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3430320fc343ff10cc3400cd033c4003100cc4f0c00000000c03cf0033f1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3ff03ffc03f303ccc3f3030fcf3ce00ccc3f0e0c3c8330e3c3380f33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 2405997207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e0cccf320334c3230f8c0d00c40f1fc00000f000300f300f0d
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 3685997207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3433103c4c0df303fc00003c00fc00031
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f8f3e0ccccf20f34c323cc8ff2
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 4965997207
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e0cccf3200c8c320cc8c3e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 6245997207
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccc3e30c8f323cf8f0d03c4c0df300000f003f0000c40cd
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 8805997207
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf83333cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 10085997207
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cf83333cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 11365997207
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf3e0cccf3200c8c3230f8f0d03c4c0df300000f003f0000c40cd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 12645997207
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccc3e30c8f323cf8f0d03c4c0df300000f003f0000c40cd
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 15205997207
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf30003103c4f000000c00f003f00
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf80330cccf323c340cd30c8c3e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 17765997207
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83333cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 19045997207
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13037cc00003c00fc00031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3333cccf3e30c8f3230f8c33
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 21605997207
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340310cc40f10303cc00003c00fc03fc0
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e3cf83333cc8cf203343cd30c8ff2
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 22885997207
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3cf83333cc80cd30c8c3e303403103c7f000003c00f300f0d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 8812397207
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0ccfff2fccbcf230fbc323f34c32033400000c40f13334f32
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21612397207
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd0f34fcd0cc40f100000c000c40cd
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf8333f3c8ff23ccbf3233cbff2
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 2415597207
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30c80cd33343cd00c433100000c00f000f1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff33f3cfff33cfbc3333c8ff230f8333
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 8815597207
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcf3ffcc3333cfbc33fcccf323f34c32033400000c40f13334c3e
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 15215597207
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cd3334fcd00c40f10000cc03f0030d
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcfc3330f8f3e00cc333
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 21615597207
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd0f34fcd0cc40f100000c000c40cd
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33f3cfff33cfbc3333c8ff230f8333
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1157997227
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc03003003c0c0f000fc0c03000cc0000030000003030cc0
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f100334c33103cc4cf31000c4c03130c300f0c33c300331
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2cf3c830f2cc3c80cf233f34303200f34c3cd03f373032
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c3380cceccfc83ff2cffc83cce
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1157997327
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc33303c8c323cc8cce00340310fc700c0000c00cc300cd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1157997367
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0cccc323cc80f200c43f1000300ccc300cd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1157997387
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc03330cc0ce3cc80f233380cd00c43f10c30000003300ccc30c32
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1157997427
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc4c33c000c40c3c000f0c03c330f330c00cc0333000f00000000c0033000cf0033cc0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc30330f0cc3cce0033830ce000cc00f20c0c83c3230c34c00d03034cc0d003340cf2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part063
