import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1588M : Machine 4 := unpackMachine4 10305823297
noncomputable def c1588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3303f0c3fc30c0cc3f030000c300303c0c30c30
noncomputable def c1588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc30cf0ff3c300f0c3cc0ff30ffcc3f0f0
noncomputable def c1588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c1588tlll c1588tllr
noncomputable def c1588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f330f0cc0f3303c0cc3fc3fff00c03030cc
noncomputable def c1588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc400f13ff300031030c4c0f1
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1588tlrl c1588tlrr
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1588tll c1588tlr
noncomputable def c1588trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf343ccd3f33430cd00c34330d0fc34f0cd
noncomputable def c1588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8ff32003c8fc320c0c8f0320f0c8f332
noncomputable def c1588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1588trll c1588trlr
noncomputable def c1588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303cc00ff003cc3030ffc8c0033300ccf03
noncomputable def c1588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fcccff0f3fcf0f30c3fc30f33c3fc0cf
noncomputable def c1588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c1588trrl c1588trrr
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1588t⟩
theorem c1588tlll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlll.values = true := by
  decide +kernel
theorem c1588tllr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tllr.values = true := by
  decide +kernel
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c1588tlll c1588tllr (by decide +kernel) c1588tlll_closed c1588tllr_closed
theorem c1588tlrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrl.values = true := by
  decide +kernel
theorem c1588tlrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlrr.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1588tlrl c1588tlrr (by decide +kernel) c1588tlrl_closed c1588tlrr_closed
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trll.values = true := by
  decide +kernel
theorem c1588trlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trlr.values = true := by
  decide +kernel
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1588trll c1588trlr (by decide +kernel) c1588trll_closed c1588trlr_closed
theorem c1588trrl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrl.values = true := by
  decide +kernel
theorem c1588trrr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trrr.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c1588trrl c1588trrr (by decide +kernel) c1588trrl_closed c1588trrr_closed
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 10625823297
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4f0c33300313cc3f3000c0c30f0c0c0c
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00f03c83f20334ccd30cb003
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 10753823297
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d33340313330fcc03c7ff03033f3000c3c30f3c0f0c
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0c0f230c8f320fcb0c3
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 10817823297
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30d0334331333003103c7f303033c3000c0c303cc0f0c
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30f3c0f0c3003f003300c0f200c8c320fcb303
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 11265823297
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0cc40f13f30f0c3330031ffc3cf03fc3f3000c3c3033c0c0c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0f3cfcf30fc0cc0f20fc8c320f34fcd3ccb333
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 11393823297
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13034ccc3c33f0c3030030f0c3f30f033ccc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc3cf00fc0ccff2ffcb333f3c80f233c8c323337ccdf0c83f2
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 11457823297
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3430d33343313330fcc00c40f1
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1594tll c1594tlr
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fcfccff3cc3f0f3c0cf33303c8c320cc8f320fc8cf3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 10245031297
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0ccc3f33cf000c3c3003c03f0
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3b00fc33cf323334fcd30c83f2
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 10248231297
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f20c380f100c3c303330ccd
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 10261031297
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3cc320fc830e33300f100c3c30fcc0ccd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 10267431297
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10334ccc3fc3ff03f33f3033c3c3000c0c303cc3cf0
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0c3b00fcc3c3323cc80320f34fcd30c83f2
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 10277031297
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0cfb00fc33cf323f34c320cc83f2
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 10280231297
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03cc320fc833e03c4cf100c3c303330ccd
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 10293031297
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f103c3cf000c3c30fcc3ff0
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f23f34c323cc833e
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 10296231297
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3cc320fc833e33300f100c3c30fcc0ccd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 10305839297
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ccc0fc3ff03f33f3003c3c3000c0c303cc3cf0
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3cf320fc80323334fcd30c8303
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 10369839297
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3c3f200c8c320c0c0cd33300f13cc003030c3c30fcc0ccd
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 10497839297
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33300f10334f3000c0c30f0c3f30
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3c0c330c83f20c0c00f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 10625839297
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3c3f200c8c320c0c0cd33300f13cc003030c3c30fcc0ccd
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 10753839297
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3c3f200c8c320c0c0cd33300f13cc003030c3c30fcc0ccd
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 10817839297
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ccc03c4f3000c0c30f0c3f30
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3c00300c8c320fc8303
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 10945839297
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10334ccc3fc3ff03f33f3033c3c3000c0c303cc3cf0
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3cf320fc80320f34fcd30c8333
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 11265839297
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1ffc0ccc3f33f3003c3c3000c0c303cc3cf0
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3cf320fc80323334fcd30c8333
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 11329839297
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3c3f200c8c320ccc0cd33300f13cc003030c3c30fcc0ccd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 11457839297
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3330fcc03c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3c33303ccf3200c8c320fc83f3
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 10305855297
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4ccc00c3c30f033ccc
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c00f3f230cbc320fc8ff2
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 10433855297
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb003f0c83f2f3f403230cb3f2
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 10625855297
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0fcb00330c8cfdf3f7c3203c7c0c3333c3000c0c3030300fd
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 11073855297
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4ccc00c3c30f033ccc
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2c0cf3f230cbc320fc8ff2
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 11137855297
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30f033ccc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0ccc33f0ccff2f0c83f2cfcbff2
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 11265855297
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3333ccc03c7cf000c3c3033c3c0c
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f2c0ccc320ff4ffdfff7c32
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 10248263297
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdc3c403dc0f4c31f0c4ccc00c3c30f3300f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03c0cec338ccecfc8ff230cbc320fcbff2
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 10251463297
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cccf0c7c3000c0c3033300f1
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b00fffcb00e33383f2cfc8c32f3f4032f0c8ff2
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 10254663297
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b00f0fc8c32f0c8cce33f40f1f0f4ccc00c3c30f0c7cfd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 10267463297
noncomputable def c1622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ff03330fcc3cc3f3000c0c30f0c3cf0
noncomputable def c1622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7f3d03f4cfd30f7c3d03c7cf1ffc4f3d
noncomputable def c1622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1622tll c1622tlr
noncomputable def c1622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383f20038c0ef0c8f32fff403230cbf32
noncomputable def c1622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cff338fce3c3bf0e333bfce
noncomputable def c1622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1622trl c1622trr
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tll_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tll.values = true := by
  decide +kernel
theorem c1622tlr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tlr.values = true := by
  decide +kernel
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1622tll c1622tlr (by decide +kernel) c1622tll_closed c1622tlr_closed
theorem c1622trl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622trl.values = true := by
  decide +kernel
theorem c1622trr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622trr.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1622trl c1622trr (by decide +kernel) c1622trl_closed c1622trr_closed
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 10280263297
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00f0fc8c32f0c8cfe33f40f1f0f4ccc00c3c30f0c7cfd
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 10283463297
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f33fbcfe0fc8c32f0cbc3e33f40f1f0f4ccc00c3c30f0c7cfd
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 10293063297
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f1ff33c31f0f4ccc0f30cf000c3c30f3c0fcc
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fcfe0fc8cfec03c3323cc8c323ff7ffdf0cbf32
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 10296263297
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3033300f1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbc323ff7ffd30c83f2
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 10299463297
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff4cfd03c7c3df3f4ccc3f33cf000c3c30ffc3c31
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3ffbffec03ccfef3fbf32f0c8f320fc83fe
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 10245071297
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7cf1c3c4cf103f7cccc330cccf0c0030c0c0c3003300f1
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fff3800fcf3bc0e0f38fceffcb3f23fcbc32c0c8c320fc8c0e
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 10251471297
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2303bc0e0fcb3f2c0c8c32f0c8ff2
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 10264271297
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec03fc32f3f4c320fc8c3df0f4ccc00c3c3003c4cfd
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 10267471297
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b00f0038c320fc8c0e33f40f103f7c3000c0c303330032
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 10277071297
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec03cc32f0c83f203c4cfd00c3c303333cfd
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 10280271297
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f33fbcfe0fc8c32f0cbc3e33f40f1f0f4ccc00c3c30f0c7cfd
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 10283471297
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec03cc32f0c83f203c4cfd00c3c303333cfd
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 10293071297
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f2f0f80f100c3c303330cfd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 10296271297
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f2f0f80f100c3c303330cfd
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 10299471297
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f133f4ffdffc0ccc00c3c30f3c0fcc
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fffec03f0cff3f83fe0fcbc3e33f8ffe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 10245079297
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c40fdf0c00cc00c303030c0ccc
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303cc0e30c83f200383ce
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 10251479297
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8cfd03f70fdf3f7ccc03c7c3000c0c3033330f1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f303bc0ec03fff2003b3f2f0c83f23fcb00e
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 10267479297
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0f0038c320fc8c0e33f40f103f7c3000c0c303330032
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 10277079297
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f230fb00f03c4cfd00c3c303330c32
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 10283479297
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ff03cc3ef0c83f2f0f8cfdf3f4ccc00c3c3003c4c32
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 10293079297
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00f0f3c0f3000c0c30f0c3f30
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfd3ff43f13330fcc03c40fd
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03cc3e3cc83f200f8f3e
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccfcf3ff0f0c3f30f3c3f0cf
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 10296279297
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3e0fc803ec03c0fd33f4ccc00c3c3003c4c32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 10299479297
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03c3f230f80fe03c4cfd00c3c303330c32
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 10241895297
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0cc8f320ff4ffd30c83f2
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 10241903297
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c7ff000c3c30f3c0ccc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cf320ff4ffd30c83f2
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 10245111297
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f0fc803230c83ce03f4ccc03c7c3000c0c300330cfd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 10248311297
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc320fc83ce03c40fd00c3c303330cfd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 10251511297
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3b00f0038c320fc80ce33f40f103f7c3000c0c303330032
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 10254711297
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fc83ce30c83323ccb00f
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 10261111297
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ffc0ccc3f33f3000c3c300cc3cf0
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f23ff4c323cc83ce
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 10267511297
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0f3b00fc33cf323ff4c320cc83f2
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 10277111297
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f20ff80f100c3c303330cfd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 10280311297
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f20ff80f100c3c303330cfd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 10283511297
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefffbcfef0f8cfe0ffbc32f3f4c3203c4030f0c0ccc33f43f2
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 10293111297
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c43f000c3c30f3c3ff0
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c3f23ff4c323cc83fe
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 10296311297
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c7ff000c3c30f3c0ccc
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c3f23ff4c323cc83fe
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 10299511297
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33c3f230c8f320ff8cfd3f300f1ffc0030f0c3cf03330ffd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 10305919297
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3f30ccc0f300f1ffc3cf03fc3c3000c0c3033c00cc
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cf320fc8c323ff40320cc83c3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 10369919297
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83c3
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 10497919297
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fc83c330c83323ccb00f
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 10625919297
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cfdffc0ccc3f30cf0f3c033000c3c30fcc0ff0
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf3cc83f23ff4c320cc83c3
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 10753919297
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83c3
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 10817919297
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd3330fcc03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33c0030c0cf3230c83320fc83c3
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 10945919297
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 11009919297
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 11265919297
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7ff03330fccf3c03f000c3c3033c0ff0
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3c03f0cf0cc8f320ff4ffd30c83f2
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 11329919297
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 11393919297
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 11457919297
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 11604967297
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0ccc3f3333000c30300cc30f0
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cc033fc43f20f38f03
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 11608167297
noncomputable def c1673tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee9417072c3baf05c1cb1d760000ca03ba505c1cb24e9417072c000f9ac1c500760000ca0000000006000038003714000f05c1c51d260000ca0
noncomputable def c1673tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee900197543bae0065d52eebe6b072c3ba40065d524e90019754bba59ac1cb0eebe6b072cbbaf05c1cb0ee966b072c93a59ac1cb24ebe6b072c
noncomputable def c1673tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2537186330412) c1673tlll c1673tllr
noncomputable def c1673tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24eb8019ab1bbae0066ac64e90019ab1bba40066ac4eeb8019ab100019ac0a040038019ab1bbae0065d500000003281000105c0a04ee90019ab1
noncomputable def c1673tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbba59ac16e4003e6b05b93ba59ac16e64e966b05b93baf05c16e64ebc1705b93ba505c16e64e941705b9bba505c16e6eebc1705b9
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008141753) c1673tlrl c1673tlrr
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2537117816660) c1673tll c1673tlr
noncomputable def c1673trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d272e0bbca75dcb82ef28000560b81e00000cd60780772e0bbca0000b814e08000560538293af9ac16e6eebe6b05b900000194e080002e0b81e
noncomputable def c1673trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x749d582e179d272e0b85e75dcb82e178077560b85e749c0cd6f29d770335bca749d582ef29d77560bbca01dc0cd6f280772e0b85e
noncomputable def c1673trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32034044874) c1673trll c1673trlr
noncomputable def c1673trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24eb800863bbbae00218ee4e9000863bbba400218eceeb800863b01dc000103c003800863b01dc0cd6179d27033585e75dc0cd6178ee9000863b
noncomputable def c1673trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75dc000119dd27033594375dc0cd650dd270000467749d582e50dd77560b943749cb82e50dd772e0b94301dd582e50c0770335943
noncomputable def c1673trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31992101187) c1673trrl c1673trrr
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024898869342) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025396901305) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x320cd73584170ac16b82c0018000), (unpackWindows 11 3 5 0x1775e4eb9dd7bba52748ee93aee749c03b80038000), c1673t⟩
theorem c1673tlll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlll.values = true := by
  decide +kernel
theorem c1673tllr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tllr.values = true := by
  decide +kernel
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2537186330412) c1673tlll c1673tllr (by decide +kernel) c1673tlll_closed c1673tllr_closed
theorem c1673tlrl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlrl.values = true := by
  decide +kernel
theorem c1673tlrr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlrr.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008141753) c1673tlrl c1673tlrr (by decide +kernel) c1673tlrl_closed c1673tlrr_closed
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2537117816660) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trll.values = true := by
  decide +kernel
theorem c1673trlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trlr.values = true := by
  decide +kernel
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32034044874) c1673trll c1673trlr (by decide +kernel) c1673trll_closed c1673trlr_closed
theorem c1673trrl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trrl.values = true := by
  decide +kernel
theorem c1673trrr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trrr.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31992101187) c1673trrl c1673trrr (by decide +kernel) c1673trrl_closed c1673trrr_closed
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024898869342) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025396901305) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 11636967297
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13330fcc03c43f000c3030c3c33f0
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc033fc43f20ff8f03
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 11640167297
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c73f000c3030c3c0ccc
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc033fc43f20ff8f03
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 11649767297
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03103c70f13333ccc00c0c0cf030031
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f003300fc03cfc8ff233cbcf20fcbff2
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 11713775297
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c300033ccc
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f000cc03f00cff2c0c83f2cfcbff2
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11713783297
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03c03fff2c00cc030fcb3f2c0c80f2c3c8ff2
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 11713799297
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032f3300f100c0c3033330f1
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f300fc03003c003cfc8ff2ffcb003
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 11713815297
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c430ccccfc33ff00f3303f30cc3c00330000c330300ccc33cf0
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3ccf0f0c00c3c033003cc33233cc8cfcd03334c3cd300c803f2
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 11713839297
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203370cd00cbccc03c4c0c00c0c3033330f1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0f00f0c0f3033c0f003300cff20fcb3f2ffcbc03
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 11713855297
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c303033ccc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03f00cff2c0c83f2cfcbff2
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 11713879297
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fdc3f4032f3300f100c0c3033330f1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc03003f00f000f003cfc8ff2ffc8c03
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 11713895297
noncomputable def c1684tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c6719a83aab19c66a000380719a83aaa01c66a2aaa80719a8000119c4600003800361400000000600eaa8000180aaaa0000600003ce23614
noncomputable def c1684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7500038d55554000e3540004e23281000038ce2740004e3389d3aab38cdd12aaace33744aaaa000dd10eaa8e33744aaaa38cdd100000003281
noncomputable def c1684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932060133800) c1684tll c1684tlr
noncomputable def c1684trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15554671aa201d8000103d5550000aa2555401c6a880754671aa200000194e080004465382555438ce3540754e338d5555538ce3540750000aa2
noncomputable def c1684trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1557007144f555d19c513eaaa8e2853b3aab38a14eeaaace2853b3aaa00214eeaaa800853b01d919c503c0038008533000f38a14cceaa8e2853b
noncomputable def c1684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466462897167) c1684trl c1684trr
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31421839573) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc719c67100e3388c0018000), (unpackWindows 6 3 5 0x2aaa9d55555403a80038000), c1684t⟩
theorem c1684tll_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tll.values = true := by
  decide +kernel
theorem c1684tlr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tlr.values = true := by
  decide +kernel
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932060133800) c1684tll c1684tlr (by decide +kernel) c1684tll_closed c1684tlr_closed
theorem c1684trl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684trl.values = true := by
  decide +kernel
theorem c1684trr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684trr.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466462897167) c1684trl c1684trr (by decide +kernel) c1684trl_closed c1684trr_closed
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31421839573) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 11713911297
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03f00cff20fcb3f2ffcb0fdc3c40fdf33003030c0ccc03c7032
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 11905767297
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003300c0f100c000c33303f2
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 11969775297
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c4030333000d
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 11969815297
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c4030333000d
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 11969831297
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fcc03c400d33c0ff000c0c303cc0ccc
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cc0300c83320fc8f03
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 11969879297
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c4030333003d
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 11969895297
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f00f40f10fc4ccc00c00f03f303f2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 11969903297
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8c0303c4030333003d
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 12036967297
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0038c0303c403033303f2
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 12052967297
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0038c0303c403033303f2
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 12078567297
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f00f8c0303c403033303f2
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 12084967297
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f0fc80f10fc4ccc00c00f03f3003e
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 12088167297
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f00f8c0303c403033303f2
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 12225815297
noncomputable def c1698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16ae1f87a801e200036c016a80787a800018de2c72aaa80787a8aaab87e1ea00038f0f914000efc3e452aaa800050c00000000602aa48000180000e000e4500000378b1c
noncomputable def c1698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb554000f094003801bc450000000ca040003f0f2815554000f09416a800056c05aa01e15b2aaae1f853c01e387e36c2aaa807853c000187e1f6016ae1f856c
noncomputable def c1698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346967472) c1698tll c1698tlr
noncomputable def c1698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79000060f01e401e18fd555000048300000194e0800061e5382b554000120d5553f0fc55b554fc3f156d550f0fc55000efc6f1155550f0fc55002c3c3f15400b3f0fc55
noncomputable def c1698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c3c6eb8c00b3f1bae35554fc3eb8ed553f0fae3002c006eb8ed550003ae355543c3eb8c003bf0c8cb000e003232c0038f0c8cb5554000eb8ed550f0fae3
noncomputable def c1698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32583419455) c1698trl c1698trr
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955366469) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3f1b1e36006f0fc00787e1e3c3c0018000), (unpackWindows 7 3 5 0x5816ad555b554aaa80038000), c1698t⟩
theorem c1698tll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tll.values = true := by
  decide +kernel
theorem c1698tlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlr.values = true := by
  decide +kernel
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346967472) c1698tll c1698tlr (by decide +kernel) c1698tll_closed c1698tlr_closed
theorem c1698trl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trl.values = true := by
  decide +kernel
theorem c1698trr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trr.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32583419455) c1698trl c1698trr (by decide +kernel) c1698trl_closed c1698trr_closed
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955366469) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 12225895297
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f133303cc3f303f03fc0cf000c3c30f3c3ff0
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf30cc3330ff4ffd0fc8f33
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 12225903297
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c7ff000c3c30f3c0ccc
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc330ff4ffd0fc8f33
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 12292967297
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f13333ccc00c000cc030c31
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c03330cfc33c338cce3fcbff2033bcce
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 12302567297
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce30cc0f100c0cccf0c43f2
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 12318567297
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff10fcbcf103c4cf13fc7c313cc4fcc00c0ccc30c7f31
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3cc330cccfce33383ce00ccf33
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 12324967297
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f13333ccc00c0c0cf030c31
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33c3f8cfe3fcbff203fbcfe
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 12334567297
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003c03330cf00f03f80f10fc8c3100c0cccf0c4cfe
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 12340967297
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc4fccf0c4ccc00c03f00f300f1
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf30cc33333f83fe3ff8f33
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 12347367297
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33cc330ff8ffe3ccc3f2f3c7ff1f0c40303330fcc03c4cfe
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 12353775297
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ccc00c3c30c033ccc
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00ccc33f0ccff2f0c83f2cfcbff2
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 12353783297
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c700d3333ccc00c3c303030031
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fff2c0ccc330fcb3f2f0c80f2c3c8ff2
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 12353799297
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fc320fc8c3303c4ccd00c3c303333ccd
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 12353839297
noncomputable def c1711tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33433cd0c334f0cd0f33430cc0f330fff03cfc3f3f0fffc000f1
noncomputable def c1711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1711tll c1711tlr
noncomputable def c1711trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc800333ccc83f323fcc83c323f0c830320ff34ffcd3c0c83332
noncomputable def c1711trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0f0fc3cc30f0cc3c0f0f0303ccc0f030cc3c333003c030f
noncomputable def c1711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1711trl c1711trr
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1711t⟩
theorem c1711tll_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tll.values = true := by
  decide +kernel
theorem c1711tlr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tlr.values = true := by
  decide +kernel
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1711tll c1711tlr (by decide +kernel) c1711tll_closed c1711tlr_closed
theorem c1711trl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711trl.values = true := by
  decide +kernel
theorem c1711trr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711trr.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1711trl c1711trr (by decide +kernel) c1711trl_closed c1711trr_closed
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 12353855297
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4ccc00c3c30f033ccc
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0ccc33f0ccff2f0c83f2cfcbff2
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 12353879297
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc3300ccc33003fc32f3f4c3203c4030f0c0ccc33f43f2
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 12353895297
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f4c32c3c7fcc03c4cfdcf33ccc0f33c0c00c3c303330fcc
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cf3ccc333cccff3330cfff2c0cf3f2f3c83f23fcbc33
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
