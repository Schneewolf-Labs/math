import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c211M : Machine 4 := unpackMachine4 18944785137
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd0ff43c1fff00c100f7cfc0ff00fc00c03f033f0ffc
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc330f08c3300fc0ff
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 18944785197
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3083c200f40fd0ff7cfc03040fc00c03f033f03c1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc3f300fc0ff
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 19091984817
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff3033833d03080c100c033000f43ce
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 25024784897
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2c3083c2c3f403d03f40c20304cccf330c0c00c0c30f0330c1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fcff3ffcf03f0fcccf3f3cc0f3ff0b033c3cf3f3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1537584817
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c300f403003040c2
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 4097584817
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000c303030c00200c00c100f40c2
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 14337584837
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33300c30300cc33c0ff000c303030c000c
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd330403dc0f40c10f333cc3f330c1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f3c23f08303c308cc20ff73fd03083c2
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cff33f03ff3c3030f0c30f0c03f
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14337584857
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4ccc3f30ff000c0c3033c0c0c
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703d03070c100f40fd
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3c2c308cc20f08fc2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03fc03fc30c3c3cf0c33f
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 14337584877
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000cc3c20000c03c20030b00c2c0f0b00fd000f400fd0030400300c0c0300cc0304c002
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc003f003ff03c3c030c03c330f0c3f03c3c0ccf0330c0c300300c0f030303c0c00c3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14337584897
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13330fcc0304ff000c0c3033c0c0c
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0c20f0b3fd03f70fd0ff40c2
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0c3c30f303000f0030c0cf03
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 14337585057
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f0b00c200f0b00fd000f400fd0030800c1f0004f0010000400300c0c0303cc000700c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ffc0f0f00c300f0fc3c33fc0f0f03f3c0fc30300c0f030303c0c00c3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 14337585097
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000c0003c000f03c2c030803c2f0f0b00fd000f400fd0030400300c0c0303cc030400c2
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff000fc00ffc0f0f00c300f0fc3c33fc0f0f03f3c0fc30300c0f030303c0c00c3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 15617584817
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0f0c20c0cf0300f40c1c30700100c000130040c2
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 16897584817
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030cc0200c00c100f40c2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 5908784817
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c33303cccc23cf40c2033833dc0f4c3d33040300cc00c100f733d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 5940784817
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfdc0f4c3d03f43c13f040c100c03f0330403d
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc30f0ff833303cc3c23f080c2cff4ffd33080fe
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 8449584817
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3f33d0308cc200f703d00c00c1330433d
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 9729584817
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3c0c20cf733d3308cc100f430100c0001030703d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 11009584817
noncomputable def c229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f278011931026400022b4004800b9314c9e00464c4004c59491900000000600000000320100080001634004d194919
noncomputable def c229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7cad16524c6d27c5949314cad16524c5327c5949314cac00464c5f2b0011931b4ac00464c5f27c594931
noncomputable def c229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3102979725617) c229tlll c229tllr
noncomputable def c229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a40002316d2b519493193e4000231532b51949314c9f46524c5f27d194931b49f46524c5f2b5194931
noncomputable def c229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d848000459430200014650c0a4f9328cb5193e408b2d46569022cb510264ca32d46569328cb51
noncomputable def c229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41072905041) c229tlrl c229tlrr
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103992138033) c229tll c229tlr
noncomputable def c229trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f27c59464ab4ac0045928004c59464a4c9f165192932b001164a4c9e0045929f27801164ab49e0045929f2b001164a
noncomputable def c229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cad4651929f27d19464ab49f4651928004d19464a4cad1651929f2b459464ab4ad1651929327d19464a
noncomputable def c229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103052613194) c229trll c229trlr
noncomputable def c229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a408b28fc099022ca3f93e408b28fc000022ca27b4ad46519280003286483000005b120c000328ca27
noncomputable def c229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x95a4ca31f6c099328c7db93e4ca31f6e4f9022c7db93e4ca328fe569328ca3f026408b1f6e569022c7db
noncomputable def c229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41123629631) c229trrl c229trrr
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141932045898) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208030794) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x146522ca0011651808b00058000), (unpackWindows 11 3 5 0x16959f2b265695a527c80995a4f7c9e993c0048000), c229t⟩
theorem c229tlll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlll.values = true := by
  decide +kernel
theorem c229tllr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tllr.values = true := by
  decide +kernel
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3102979725617) c229tlll c229tllr (by decide +kernel) c229tlll_closed c229tllr_closed
theorem c229tlrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrl.values = true := by
  decide +kernel
theorem c229tlrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlrr.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41072905041) c229tlrl c229tlrr (by decide +kernel) c229tlrl_closed c229tlrr_closed
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103992138033) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trll.values = true := by
  decide +kernel
theorem c229trlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trlr.values = true := by
  decide +kernel
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103052613194) c229trll c229trlr (by decide +kernel) c229trll_closed c229trlr_closed
theorem c229trrl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrl.values = true := by
  decide +kernel
theorem c229trrr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trrr.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41123629631) c229trrl c229trrr (by decide +kernel) c229trrl_closed c229trrr_closed
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141932045898) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208030794) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 14849584817
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4fc100f40c100c0cf03fc0cc1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc20ccccc20ff73fd03083c2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21249584817
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf403dc0f433d33043c100c00f00304fc1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0f08fc20ccc0c2c3f43fdcff4cc2
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 22529584817
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff33d0308cc200f703d00c00c1330433d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 23809584817
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cff33d0308cc200f703d00c00c1330433d
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 25108784817
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33303cccc23cf40c2033833dc0f4c3d33040300cc00c100f733d
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 25140784817
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3dc0f4c3d0cf43c13f040c100c03f0330403d
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30cfcfc203f83330308cc2c3f43fdcff43c2
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 5956784817
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc30f3308c0e0ccc03dc0f40c100c303033040c2
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 18756784817
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30803dc0f4cc100c30300307cc1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f30bc0e0ccfcf3
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 25156784817
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf4cc13f0403dc3c33f000c3030ccc00c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf0e0ccc0f33308fc2c3f73fd0308c0e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 4737584817
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc330ccccf3c0080c200c00c100f4c33
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 8577584837
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cc100f4c0c00c3030ccc00c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f0c3c333ccf40c23308cf3
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 8577584857
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c30400100c0c0cf033001
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c308333cccff33
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 8577584937
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f030833333cc0c100c000c303003d
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8577584957
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc03d00c0c0c03040c2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8577584997
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccccf3003c03d00c0c0c03040c2
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 8577585057
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0040c1c30400100c0c3cf0f3001
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf33c308333cccff33
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8577585077
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccf30308333003c03d3008c3c00c003c0307c02
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 8577585137
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c100f433d3cf00fc00c03f030f00c1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf303083c20cccff3
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 8577585157
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03c0c20cf40fd030403030f0f3c00f43c2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 8577585197
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf0ccccf3f03c03d0cf4c3c00c033003040c2
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 9876784817
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f033833333ccc3d0cf40c100c033000f40c2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 9908784817
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d3cf40fd0f0403d00c03f00304c3d
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf30f080fe0cccff3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 14987184817
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3383ce00380c2c3080cef3f403d33f40c100c3c30c304002
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0fff33ccccf3333ccc33f0cc0333f3bfcec0cc333
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 14999984817
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd000f40f3d3c3f7fff0000c3f030fcfc000c1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3cf33c0fc03330330833ce0ff3830f3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 15015984817
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f0ffffe0ff8ffe0ccccfdf3f40c100c3c3000f40c2
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 15019184817
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3f7c02030803d00c3c300304cfd
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf330ffffef3f83fe3ff8333
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 16257584817
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccc0c2c30403df004030000700103070c2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 17537584817
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccccf330ffc0200c00c100f40c2
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 21377584837
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3ccf330ccf333fccc0c2c30403df330030c030ccc03070c2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 21377584857
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff733dc0f433d03f40c10f04ccc00c00f03f3003d
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc33ffcfc33333cc3c20308cc23f08ff3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 21377584897
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2030403d0ff4ccc00c0cf03fc0fcc
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03f0ccccf33fcfc3f
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 21377584937
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc0c20ccccf3030403d00c030c333033d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 21377584957
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33333cfc3f00f433d00c0ccc03040c2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21377584997
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d0cf40fd3f300c100c00f033303c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff30f0833333cfc3f
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 21377585137
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43fc00c03f033f0ffc
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf303083c20cccff3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 21377585157
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f030803d0ff4ffc00c0cfc03043c2
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21377585197
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0403d03f4ffc00c03f033f00c1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcff30f0833333cfc3f
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22676784817
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fc0c233f4ffd00f40300cc00c10cf43ce
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 22708784817
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff43c100c03f0030403d
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30f083fe0cccff3
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 78704877
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 142704877
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d3333ccc00c0c303030001
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 206704877
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 270704877
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 398704877
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038003cfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 462704877
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c13333ccc00c0c303030001
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 526704877
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 718704877
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 782704877
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f700130040c13333ccc00c0c303030001
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 910704877
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf00e00ccc33cfc8ff203cb0f20fcbff2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 1038704877
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f04c0c33300f000c0c30c3c3ccc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033cfc8ff2ffc80f2c3cb0fd00f40fdc0c83f2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1102704877
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1166704877
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcbff2c0383f2c0c80f2c3cb3f2
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 94704877
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00fff2cfc8ff2c038cf2f3c80f2c3f7032c3c83f2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 158704877
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f700103070c13333ccc00c0c303030001
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fff2c038c030fcb3f2c0c80f2c3c8ff2
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 222704877
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ffcb00e300f3f203cb0f20fc8ff2
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 286704877
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0cb0c100f40fd3333ccc00c0c3030300c1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc033fcbff2c3c83f2cfcb00e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 414704877
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdf3300c1c304c0cf03000c00c0c30c030ccc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00cff2ffcb00ec3c83f200cb03203cb3f2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 478704877
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4030100304f0cc000c330300c0300c01
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c00ce3c00c33f2303f4c032003cbc00e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3300), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 798704877
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c13333ccc00c0c303030001
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccff2ffcb00ec3c83f2c3f703203cb3f2
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 926704877
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffcb00e30cf3f203cb0f20fc8ff2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 1054704877
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d003f4f0cc0030403c10c03000cc000c33030003c030cc
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cfc00e000cc30330cfc8000e300c800f200fc8c00e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1118704877
noncomputable def c291tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c291tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33330cc3c3303ccc0fc333f0ccf030330cccc3030cc
noncomputable def c291tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c291tlll c291tllr
noncomputable def c291tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf4003d030f4033d3ff3000c1ccf30f3cccff300cc1
noncomputable def c291tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cb3cfd30ff4cffd033f4ccfd303f430fdcc3f43cfd
noncomputable def c291tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c291tlrl c291tlrr
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c291tll c291tlr
noncomputable def c291trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc803f230fc833f2303c80cf230cc8cf32003c8ccf2
noncomputable def c291trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c38c30ef0c38cf0ef0038cc0e0ffcb3ff23003bcc0e
noncomputable def c291trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c291trll c291trlr
noncomputable def c291trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cccfcef3f38303300f38c3cef0338cccef333bc3ce
noncomputable def c291trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccc0f330fccf3f330cccf33330f0cf3c333f0ccf333
noncomputable def c291trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c291trrl c291trrr
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c291t⟩
theorem c291tlll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlll.values = true := by
  decide +kernel
theorem c291tllr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tllr.values = true := by
  decide +kernel
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c291tlll c291tllr (by decide +kernel) c291tlll_closed c291tllr_closed
theorem c291tlrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrl.values = true := by
  decide +kernel
theorem c291tlrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlrr.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c291tlrl c291tlrr (by decide +kernel) c291tlrl_closed c291tlrr_closed
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trll.values = true := by
  decide +kernel
theorem c291trlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trlr.values = true := by
  decide +kernel
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c291trll c291trlr (by decide +kernel) c291trll_closed c291trlr_closed
theorem c291trrl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrl.values = true := by
  decide +kernel
theorem c291trrr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trrr.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c291trrl c291trrr (by decide +kernel) c291trrl_closed c291trrr_closed
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 110704877
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c0c3330c3000c30303033ccc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c03cfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 174704877
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c13333ccc00c0c303030001
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 238704877
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 302704877
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f03e000f003cfc8ff203cb0f20fcbff2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 430704877
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ccc03070c1c030c0c00c0c300030ccc
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cff2ffcb03ec3c83f200cb03203cb3f2
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 494704877
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40c1c30403df030ccc00c0c303033ccc
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300f3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 558704877
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ffc803ec0fb3f203cb0f20fc8ff2
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 814704877
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c13333ccc00c0c303030001
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 942704877
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffcb03e30cf3f203cb0f20fc8ff2
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1070704877
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f7ccc03070c103330cc00c0c303030ccc
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfff200fb03e0fcb3f2c0c80f2c3c8ff2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 1134704877
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 126704877
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403d3030ccc00c0c30c033ccc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fff2c0f8cc30fcb3f2c0c80f2c3c8ff2
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 190704877
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc30403dc0f4cccf330c0c00c0c30f0300c1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ef3c83f203cb0f233cb3f2
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 254704877
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3ffcb03e330f3f203cb0f20fc8ff2
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 446704877
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30403d3333ccc030730c3c30c0c00c0c300c33f0c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f2c3f703203cb3f2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 510704877
noncomputable def c307tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x237233c00000d4643cf523000350717004d48c000d41c5c0004cf000003519000004c00000142c0000000000000c0004d41c0000003007237070000000c0148dc8c000001c34
noncomputable def c307tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x133d48c035065c6c0133cf4196d0519000133d065b414643cf52300d41971b0f3cf3d065b414644cf3cf3505d0519004cf3cd417414640000133505d0519133cf3d065b41464
noncomputable def c307tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1098020472063530084) c307tlll c307tllr
noncomputable def c307tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x10d4174194d00000435065b808400004c000d4193d52372300035064f400135000000d91d0000000000031004000001065b204010000040000002c3637237000000d91d
noncomputable def c307tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x4d40000001c0804cf51065b4198d0004d44196d06634f3cf51065b4198d3cf3d43505d0663533cf50d4174198d0133d43505d0663533cf51065b4198d
noncomputable def c307tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 79165726809965) c307tlrl c307tlrr
noncomputable def c307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 75592314016892) c307tll c307tlr
noncomputable def c307trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x135003505e3424d48dc00000d8d08f3cf5003505e3424cf3d400d4178d0800000105d0653120133d40000003439c8cf50000000d0e00000000000b4c48f52370000036342
noncomputable def c307trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xf3cf3d96d064f524cf3cf4174193d4804cf3d05d064f520004cf4174193d4800004c000364f524cf3d435065b8d0804cf50d4196e34200000000d4196d38f3cf3d05d064f52
noncomputable def c307trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1098021846455345986) c307trll c307trlr
noncomputable def c307trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1352370035065b8e5237230000d93dc8000010d4197d3823d48dc00d4196e38011350000d417660133cf65b4193d4800133d96d064f5200001365b4193d48f52370000d41766
noncomputable def c307trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1352335065b41ccf3d48cd4196d0734cf52335065b41ccf3d48c03505d0730004cf00000d414e37233c00003505300011300d417414d33d48c03505d073
noncomputable def c307trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 56934975491) c307trrl c307trrr
noncomputable def c307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1386250900485853010) c307trl c307trr
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2554164411812022018) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x35065b00d41900d4174196d03505d000035000000d000003000000), (unpackWindows 20 4 6 0x5237230135234cf5233cf5238dc8dc4d48dc3d48dc0004d40133d44cf3d43cf3d40001130000138dc8cf0004cf0133cf4cf3cf3cf3cf000004000000), c307t⟩
theorem c307tlll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlll.values = true := by
  decide +kernel
theorem c307tllr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tllr.values = true := by
  decide +kernel
theorem c307tll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1098020472063530084) c307tlll c307tllr (by decide +kernel) c307tlll_closed c307tllr_closed
theorem c307tlrl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlrl.values = true := by
  decide +kernel
theorem c307tlrr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlrr.values = true := by
  decide +kernel
theorem c307tlr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 79165726809965) c307tlrl c307tlrr (by decide +kernel) c307tlrl_closed c307tlrr_closed
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 75592314016892) c307tll c307tlr (by decide +kernel) c307tll_closed c307tlr_closed
theorem c307trll_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trll.values = true := by
  decide +kernel
theorem c307trlr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trlr.values = true := by
  decide +kernel
theorem c307trl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1098021846455345986) c307trll c307trlr (by decide +kernel) c307trll_closed c307trlr_closed
theorem c307trrl_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trrl.values = true := by
  decide +kernel
theorem c307trrr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trrr.values = true := by
  decide +kernel
theorem c307trr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 56934975491) c307trrl c307trrr (by decide +kernel) c307trrl_closed c307trrr_closed
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 3) c307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1386250900485853010) c307trl c307trr (by decide +kernel) c307trl_closed c307trr_closed
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 3) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2554164411812022018) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 766704877
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfff2c0f8cf30fcb3f2c0c80f2c3c8ff2
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 1086704877
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff40ffd000f400c103f04c0fd03f30f0cc0cf300ff0000c330300c0303fcc
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffccf0f303ff8cffe0cfccc0fe00ff80ff2003c833f2f00f8c3fe
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 1150704877
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd03ff4c0fd03f04003d00ff433cc0ff30300c000c330303c33000c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff333ff8f0f30cfccc0fe30ff80ff2003c833f2f00f80ffe
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 1473904897
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 2753904897
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d3333ccc00c0c303030001
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 4033904897
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 5313904897
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8003c00f3f203cb0f20fc8ff2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 9153904897
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070013007c013333ccc00c0c303030001
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f203f70fd00c83f2
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 11713904897
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00cb0c100f40fd3333ccc00c0c3030300c1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f003300fc03cfc8ff203cb0f20fcbff2
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 14273904897
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4ccc00c0c303033ccc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcbff2c00c3f200c80f2c3cb3f2
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 15553904897
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f700130040c13333ccc00c0c303030001
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb003c3c83f2c3f403203cb3f2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 18113904897
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd3333ccc00c0c3030300c1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffff2c00cc030fcb3f2c0c80f2c3c8ff2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 21953904897
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc304cc1f304cccf330c0c00c0c30f0300c1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03fcfc8ff2ffc8cf2f3c80f2c3f4032c3c83f2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23233904897
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403df030ccc00c0c303033ccc
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff2ffcb003f3c83f203cb0f233cb3f2
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1665904897
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf7003d30307f0cc00307c0c10c330300ccc0303030000c30030cc0c0f0cc
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff3f2ccfc8f3f23000fc0f200fc800f2303f7c0fd303c833f2
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 2) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 2945904897
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fd000f400fd003040001c000700c13c33030cccc3333030000c030300c033f0cc
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00ffcfcb33f23cfc8c003f0fcb03f230fcb00f2f03f400f200fc833f2
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 4225904897
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f4c0fd000f400c1c030400fd3c33030cccc3333030000c030300c033f0cc
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00ffcfcb33f23cfc8c003f0fcb03f230fcb00f2c00c800f200fc833f2
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 2) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 8065904897
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03c0fd03c83f233300c100c0c30303003d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 9345904897
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x1cc330f0ccfc330300c000c03030cc0c030cc
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0307f00100307300130007c0010c004f001
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb00f200fcbc0fd003f700fd303f400f2
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003cf3f2f0fc833f2ccfcbf3f2
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 2) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 11905904897
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f00f000c0f20fcb00300f4ccc030400c00c0c3030300fd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 14465904897
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f7f0cc00304003d0c03030cc000c03030cc0c0f0cc
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffcfc8c003300fc33f2f03f400f200fc8f3f2
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 15745904897
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f700c1000f73001c0004c00100307f0cccc330f0cc0c03000300c0c330300c3300001
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03f3000cc03f3cfc833f2ccfcbf3f230fc803f2c0fc800f2303f7c0fdc03cbc3f2
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
