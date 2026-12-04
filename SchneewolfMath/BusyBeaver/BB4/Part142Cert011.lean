import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c591M : Machine 4 := unpackMachine4 713443277
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc33f33c3ccc0f2f003bf0f3f00cb000100304330c000c3f00c3c3300332
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 719851277
noncomputable def c592tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330330cccc33f30c0c030f00c000c0303000033f00c
noncomputable def c592tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332300cbc03200ccb00cd0030700c1003340032
noncomputable def c592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c592tll c592tlr
noncomputable def c592trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c03cc30f3cc3cf0033303cbc0f2f003800f3
noncomputable def c592trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c592trl c592trr
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c592t⟩
theorem c592tll_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tll.values = true := by
  decide +kernel
theorem c592tlr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tlr.values = true := by
  decide +kernel
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c592tll c592tlr (by decide +kernel) c592tll_closed c592tlr_closed
theorem c592trl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trl.values = true := by
  decide +kernel
theorem c592trr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592trr.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c592trl c592trr (by decide +kernel) c592trl_closed c592trr_closed
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 719859277
noncomputable def c593tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ccfc330330cccc33f30ccc030f00c000c030300c033f00c
noncomputable def c593tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb0032300cbc0320033700cd0030700c1000340032
noncomputable def c593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c593tll c593tlr
noncomputable def c593trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf00f3f03cc30f3f003b0033f0cc8c0f2f03c800f3
noncomputable def c593trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3f33ccfcf3fc3cc0cf3c33cffcf3
noncomputable def c593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c593trl c593trr
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c593t⟩
theorem c593tll_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tll.values = true := by
  decide +kernel
theorem c593tlr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tlr.values = true := by
  decide +kernel
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c593tll c593tlr (by decide +kernel) c593tll_closed c593tlr_closed
theorem c593trl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trl.values = true := by
  decide +kernel
theorem c593trr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593trr.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c593trl c593trr (by decide +kernel) c593trl_closed c593trr_closed
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 719867277
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ccbc332c033700c1003340332fc333f30c3c330330c000c03030ccc3000c1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccfcf3ff3cf33f3c33cf0033033cfc00ef03c8000e000cfccf3
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 719891277
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5623e6dd8400000643828e18000f896bea807c56c0000000c8040988f9b761f562000f172b1c007cdb00262000f1300048064c1c000000006030c480001804c7001f36c13ea807c56c
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d5f0f9babb001201ce38ebea80778ab0000321d20d3ea80778ab027c3e6eaeebeaf36ef46f554000efc8004f36ef46ac70000183809c00039924fabcdbbd1a3860000483
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313186252302) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f3601900018000), (unpackWindows 11 3 5 0x1eaf809f56384c715f553eafab102631c300048000), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313186252302) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 719907277
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x332c0cc800cd0030700c1c0337f30c3c330330c000c03030ccc33f0cc
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f33f3cffcf3ccfcc0cf3c33cfc00e303cbc0f2c00cfccf3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 719931277
noncomputable def c597tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cc0cc33330cfcc30f00c000c030300c033f00c
noncomputable def c597tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccbc03200ccb00fd0030700c1003f4c032
noncomputable def c597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c597tll c597tlr
noncomputable def c597trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30f33c3cf0033303cbc0f2f003830f3
noncomputable def c597trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcffcf3c33cfccf33f3cc33f3
noncomputable def c597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c597trl c597trr
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c597t⟩
theorem c597tll_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tll.values = true := by
  decide +kernel
theorem c597tlr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tlr.values = true := by
  decide +kernel
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c597tll c597tlr (by decide +kernel) c597tll_closed c597tlr_closed
theorem c597trl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trl.values = true := by
  decide +kernel
theorem c597trr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597trr.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c597trl c597trr (by decide +kernel) c597trl_closed c597trr_closed
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 719939277
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c007f30c3c333f0cc0cc33330c000c03030cc0c0f30c
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30332303f7c0fd00cc800fdc0304303dcc0f700fd
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0033300cc0cf3f0038300ef0cc8c0f2f03cb300e
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3f33cc3cf3cf3cffcf3
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 719947277
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3cc33f30c3c330330c000c03030cc0c3330c
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c0fdc030400fdc03f7c0fd
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3300cc0cf3c33cf300ef03cbc00e0c03b0033
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcffcf30f3cf3cf33f3cc33f3
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 719995277
noncomputable def c600tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ccfcc3030cccc333330c000c030300cc30f30c
noncomputable def c600tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2c0cc8c332f0ccb00fd0030700c1003f40332
noncomputable def c600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c600tll c600tlr
noncomputable def c600trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3333cfccf30f3cc0cf33003bc00ec00cf0cf3
noncomputable def c600trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccc3f3ff3cc03f3c0fcfc3f3
noncomputable def c600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c600trl c600trr
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c600t⟩
theorem c600tll_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tll.values = true := by
  decide +kernel
theorem c600tlr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tlr.values = true := by
  decide +kernel
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c600tll c600tlr (by decide +kernel) c600tll_closed c600tlr_closed
theorem c600trl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trl.values = true := by
  decide +kernel
theorem c600trr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600trr.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c600trl c600trr (by decide +kernel) c600trl_closed c600trr_closed
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 726251277
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cdcc334f0cd00304330c3c33030cd3c033c00ccc033f030000c0f03030033f00c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f3fc3cf30f33c3cc0cf3f03cfc00e303cc0332300cbc032303c830f3
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 726259277
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003430cdc000400c130037f00c0cc33f030000c0f0303c030f0cc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30cfcc30f33c3cff0f300cc8c0f2fc334c032f00cbc00e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 726267277
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3300c10337c0c3c33c3000c0c303033f0c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf00e0c3b0f20ccb332003b30e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 726291277
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdf333f0c33300c10c30c0cf033c3000c0c300cc0f0c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf303cccf30fcf0f2c03b332c0c833203cb30e
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 726299277
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d0c040c13037ccc3c33f0c303003030c3c30f030001
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cf00ecc38cf3cccb0320ccbccd0334ccd00cb0f2
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 726307277
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3340320337ccc0304ccd3c30c0cf033c3000c0c300033f0c
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fc380f3f3cc30ecc3b0f20ccb332c038f0e
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 726331277
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7f0cf3300c13033c0c00c0c30f0c0f0c
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c3cb00ec0c8332cccb30e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 726339277
noncomputable def c608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0c30f0c0c0c
noncomputable def c608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3dfc040c1f307c3d
noncomputable def c608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c608tll c608tlr
noncomputable def c608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303b0f2c038332f3f4032c0cb332
noncomputable def c608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3cc38f0efc38cf3
noncomputable def c608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c608trl c608trr
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tll_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tll.values = true := by
  decide +kernel
theorem c608tlr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tlr.values = true := by
  decide +kernel
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c608tll c608tlr (by decide +kernel) c608tll_closed c608tlr_closed
theorem c608trl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trl.values = true := by
  decide +kernel
theorem c608trr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608trr.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c608trl c608trr (by decide +kernel) c608trl_closed c608trr_closed
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 726347277
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f403203f7ccc0304cfd3c30c0cf033c3000c0c300033f0c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff0e03cfcf3cc38c0ef03b0f20ccb332c038f0e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 726371277
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc03f0303033000c0c30f0c0f30
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f04fccfc33ccc0f33fcc
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b3f2c03b332f3f70320ccb0f2
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3c3383cecf38cf3
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 726379277
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f40c1f333fcc0f04f0c3033c0c3cc003030c3c30fcc3f0c
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f3c33b3ce33cf00ec3cb3f20cc8ffdfff7032cccb30e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 726387277
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0c0cf03033000c0c30f0c0f30
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03040fd33f4fccfc30cccf333fcc
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cecfcb00ecc3b0f20ccb33203c83f2
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3cf38fceff38cf3
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 729451277
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3333000c30300cc0c0c
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034cc13007c010307cc1
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e303b0f2c0c8332ccc800e
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3cc38f0efc38cf3
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 729459277
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12fa000050e7be80000e080000064382025e002994400000032010000a67349400d014cb710012a65a9312f7800aa44025e05329100048064a1c00000000601ef78000a1c025e000e911ef78000a64
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4bde0065f4def780197d3025e0545f4def780077d3001201c5f4c004a9917d30000cb4d20c00029969ea0000321d20c004814ce3e7be800032a92fa000a8b2026805323692f780077d3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339074706) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14cb014c001401900018000), (unpackWindows 5 3 5 0x3def4bde04bc0048000), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339074706) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 729467277
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 729491277
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0304c01f00400df330f0cfc30c0c00c000cf030001
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf30e03cfcf3303800ec03b332c0c8332c3cbc0e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 729499277
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 729507277
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037c010304c0d0007f0cf333c0c00c0c0c3c30c01
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cc380f3f3cf00e303b0f20ccb332003bc0e
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 729515277
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xd00334f0cc3c00400c10cfc03ff0000c030300c3c0330c
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc033303ccc0cf3f0038300e03f340332303c80033
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 729531277
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf030f3000c0c30f0c3f30
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f7c01f33000130040c1
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b332c3cb03233f7cfd00c8332
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3303bc0ecc38cf3
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 729539277
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3dfc07c013c040c10007f0cf333c0c00c0c0c3c30c01
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf30e03cfcf3303800ec03b332c0c8332c3cbc0e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 729571277
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc300cc3333c0c00c00f03030f0c
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f4f010004c01f007f01
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecfc800ec03b33200cb0320ccb0f2
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3ce0c3b30ec3380f3
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 729579277
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf007fcc0004c013c33f0c00c0c0cf033ccc
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f403dfc040c10f04c3d
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b0f2cfc800ec0c83323ff7ffd00cb332
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3cef03b30ec3380f3
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 729587277
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc013333ccc0004f0c00c0c0cf033f0c
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3d0c040c100f7c3d
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ec038c0ef03b0f20ccb33203c800e
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf3333bcce03cfcf3
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 729595277
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x190e092fa000050e025e002994400000032010000a66b295efa0000382025e05329712f7800aa447bde00029700048064a1c00000000601ef78000a1c025e000e910004a99a964
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f780177d37bde005df4c00480717d34bde001df4def780077d3025e0545f4c0000c874830000cd6520c004814cd3e7be80002ea92fa000a8b202640532fa8004a9977cb
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339074706) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14cd014c001401900018000), (unpackWindows 5 3 5 0x3def4bde04bc0048000), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339074706) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 8412643277
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332c0cbccc0304c32fc3030c3c30c0c00c0330f030ccc
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff30fccff3033c0f333cf00e03cb0f2cc3bcf3
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 21212643277
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333c0c00c03f03030f0c
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb032ff300c10f04c32
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b00efccb0f2cfcb30e
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcff303cccf3f3cfff3
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 735859277
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33400c1f0034f0cd0cc30f0cc000c3f030fc0330001
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3cff0f3033ccf03300cc8c0f2f003bf033
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 735891277
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3370320304cccf330ccd3c33c0c0c33f3000c3c303033f0c
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf303cccf30fcf30e30cf0f2ccc80f2c03bc33
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 735899277
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0d030400df037ccc3c33f0c3030030f0c3f30f030001
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303ccc33f0cccf3c03b332c3cb032f3340320ccb30e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 735971277
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c30ff0ffc0c0c33c3cf000c3c30fcc03f0
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fdff300c1f3303cc3f303c1
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b30e033b0cec3cb3f2c0c8332cccb00e
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33ccff3330cfc330ccc0f3
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 735979277
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc3ff0
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdff300c10f07cfd
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b30ec33b3f20ccb332c3cb00e
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 742259277
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c330330cccc33f30ccc030f00c000c330300c033f00c
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb0032300cbc032c0037c0cd0000400c1c03040032
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cfc0f30c3cf30f3f00f800f3f0cc8c0f2f03cb00f3
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 742291277
noncomputable def c634tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3f3300fcc33f300ccc33330000c3303000cc0f330
noncomputable def c634tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cccc30030c30c33c30ccc030f00ccf3c333f0cffc3f00c
noncomputable def c634tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c634tlll c634tllr
noncomputable def c634tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcccff333f0cc0f3333ccc0c33330ccfcc303f0ccfc30f0cc
noncomputable def c634tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccd0f337c0cd03334cccd003040cc13cf333fcc3ff30c0cd
noncomputable def c634tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c634tlrl c634tlrr
noncomputable def c634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c634tll c634tlr
noncomputable def c634trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03c8c032f00c80332f0f34cfcd3f337fccd30f37cfcd
noncomputable def c634trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ef0cf8cff2300fbc03e333cbccf2f03c80cf2c33c8c3f2
noncomputable def c634trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c634trll c634trlr
noncomputable def c634trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cfc3fe33ffbcffe333fbccfef3cf8c0fef03f8c3fe
noncomputable def c634trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f33cfcff3f330fcfc3f3fc3cc0cf300fcc33f3
noncomputable def c634trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c634trrl c634trrr
noncomputable def c634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c634trl c634trr
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c634t⟩
theorem c634tlll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlll.values = true := by
  decide +kernel
theorem c634tllr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tllr.values = true := by
  decide +kernel
theorem c634tll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c634tlll c634tllr (by decide +kernel) c634tlll_closed c634tllr_closed
theorem c634tlrl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlrl.values = true := by
  decide +kernel
theorem c634tlrr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlrr.values = true := by
  decide +kernel
theorem c634tlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c634tlrl c634tlrr (by decide +kernel) c634tlrl_closed c634tlrr_closed
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c634tll c634tlr (by decide +kernel) c634tll_closed c634tlr_closed
theorem c634trll_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trll.values = true := by
  decide +kernel
theorem c634trlr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trlr.values = true := by
  decide +kernel
theorem c634trl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c634trll c634trlr (by decide +kernel) c634trll_closed c634trlr_closed
theorem c634trrl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trrl.values = true := by
  decide +kernel
theorem c634trrr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trrr.values = true := by
  decide +kernel
theorem c634trr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c634trrl c634trrr (by decide +kernel) c634trrl_closed c634trrr_closed
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c634trl c634trr (by decide +kernel) c634trl_closed c634trr_closed
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 742299277
noncomputable def c635tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c635tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc330f0cf3c333f0cfcc0ff303ccc3f3300fcc3ff30
noncomputable def c635tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c635tllll c635tlllr
noncomputable def c635tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33fc0c0cc33330c0f0333c0ccc030f00cfc030fc0c
noncomputable def c635tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccc3c333f0cccf333ff0c0fc333f0c3fc3330cc
noncomputable def c635tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c635tllrl c635tllrr
noncomputable def c635tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c635tlll c635tllr
noncomputable def c635tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00400010c0073001cff30ffccccf30f3ccfcf33ffcc
noncomputable def c635tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc043301ccc04f3013f007fc01030043c01cf0040301
noncomputable def c635tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c635tlrll c635tlrlr
noncomputable def c635tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c037c00d0c037300d00304000dcfc04ff01ffc04c00d
noncomputable def c635tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30d3f037fc0d00c343c0d03034cc0df30373c0d
noncomputable def c635tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c635tlrrl c635tlrrr
noncomputable def c635tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c635tlrl c635tlrr
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c635tll c635tlr
noncomputable def c635trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337c0cd0c33730cdfcc3400cd0cc37330d3cc34c0cd
noncomputable def c635trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f37fccd30f37c3cd0f3373ccd03334cccdf3334fccd
noncomputable def c635trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c635trlll c635trllr
noncomputable def c635trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8033230ccbc332030c8cc32000c8c032f00cbcc32
noncomputable def c635trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ef0fc8cff2f3fcbccf2303cbc0f2333c8c3f2
noncomputable def c635trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249650) c635trlrl c635trlrr
noncomputable def c635trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c635trll c635trlr
noncomputable def c635trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f8cc3ef30f83c3e3c0fbf03ef00f8303ecc0f80c3e
noncomputable def c635trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffbc0fe333fbccfe33cfbcf3eff0f8c33ef0cf8c0fe
noncomputable def c635trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c635trrll c635trrlr
noncomputable def c635trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cff0f3033cc3cf30c3cf30f333ffbcffe003ccf0f3
noncomputable def c635trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffccf3f3ff3cc33f3ccfcff3f3
noncomputable def c635trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c635trrrl c635trrrr
noncomputable def c635trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c635trrl c635trrr
noncomputable def c635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c635trl c635trr
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c635t⟩
theorem c635tllll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllll.values = true := by
  decide +kernel
theorem c635tlllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlllr.values = true := by
  decide +kernel
theorem c635tlll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c635tllll c635tlllr (by decide +kernel) c635tllll_closed c635tlllr_closed
theorem c635tllrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllrl.values = true := by
  decide +kernel
theorem c635tllrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllrr.values = true := by
  decide +kernel
theorem c635tllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c635tllrl c635tllrr (by decide +kernel) c635tllrl_closed c635tllrr_closed
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c635tlll c635tllr (by decide +kernel) c635tlll_closed c635tllr_closed
theorem c635tlrll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrll.values = true := by
  decide +kernel
theorem c635tlrlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrlr.values = true := by
  decide +kernel
theorem c635tlrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c635tlrll c635tlrlr (by decide +kernel) c635tlrll_closed c635tlrlr_closed
theorem c635tlrrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrrl.values = true := by
  decide +kernel
theorem c635tlrrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrrr.values = true := by
  decide +kernel
theorem c635tlrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c635tlrrl c635tlrrr (by decide +kernel) c635tlrrl_closed c635tlrrr_closed
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c635tlrl c635tlrr (by decide +kernel) c635tlrl_closed c635tlrr_closed
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635trlll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlll.values = true := by
  decide +kernel
theorem c635trllr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trllr.values = true := by
  decide +kernel
theorem c635trll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c635trlll c635trllr (by decide +kernel) c635trlll_closed c635trllr_closed
theorem c635trlrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlrl.values = true := by
  decide +kernel
theorem c635trlrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlrr.values = true := by
  decide +kernel
theorem c635trlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249650) c635trlrl c635trlrr (by decide +kernel) c635trlrl_closed c635trlrr_closed
theorem c635trl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c635trll c635trlr (by decide +kernel) c635trll_closed c635trlr_closed
theorem c635trrll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrll.values = true := by
  decide +kernel
theorem c635trrlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrlr.values = true := by
  decide +kernel
theorem c635trrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c635trrll c635trrlr (by decide +kernel) c635trrll_closed c635trrlr_closed
theorem c635trrrl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrrl.values = true := by
  decide +kernel
theorem c635trrrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrrr.values = true := by
  decide +kernel
theorem c635trrr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c635trrrl c635trrrr (by decide +kernel) c635trrrl_closed c635trrrr_closed
theorem c635trr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c635trrl c635trrr (by decide +kernel) c635trrl_closed c635trrr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c635trl c635trr (by decide +kernel) c635trl_closed c635trr_closed
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 742371277
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c6c000f2d40048f2fec5026201e5f601aa807953c0262000ed30000000320100120192c72b188000b1c55620002c72aaa800050c0000000060236680001808c620002c7000065fdd24
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x155880078db001201ce36e31880078db0000321d20eaaa80078abac62001e36c09b0003992d554000eb9800000643828c6c0000e0ab1b00003824c6c0001a3800d0f2faf6
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026114) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e5e01900018000), (unpackWindows 11 3 5 0x6931b0355aaaaaac6b18c6310263aaa80048000), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026114) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 742379277
noncomputable def c637tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc3f3f00ffc333f0000c330300cfc0f3f0
noncomputable def c637tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3303f0ccc333f00cfffc3300c3c030330c
noncomputable def c637tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c637tlll c637tllr
noncomputable def c637tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0733c13cf0400c13cf333fcc3ff3033c1
noncomputable def c637tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff7c0fd03ff7ffc10ff073fc13ff04c0fd
noncomputable def c637tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c637tlrl c637tlrr
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c637tll c637tlr
noncomputable def c637trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccbc03200ccbfffd0fff73ffd3fff4c032
noncomputable def c637trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf8cf3ef3cfbc03e30fc8cff2300f80f3e
noncomputable def c637trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c637trll c637trlr
noncomputable def c637trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffbc3fe33ffbc0fe3fcfbff3e303f8c3fe
noncomputable def c637trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf33f30ffcc0cf3cc3ccf0f3fc3cc33f3
noncomputable def c637trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c637trrl c637trrr
noncomputable def c637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c637trl c637trr
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c637t⟩
theorem c637tlll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlll.values = true := by
  decide +kernel
theorem c637tllr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tllr.values = true := by
  decide +kernel
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c637tlll c637tllr (by decide +kernel) c637tlll_closed c637tllr_closed
theorem c637tlrl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlrl.values = true := by
  decide +kernel
theorem c637tlrr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlrr.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c637tlrl c637tlrr (by decide +kernel) c637tlrl_closed c637tlrr_closed
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637trll_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trll.values = true := by
  decide +kernel
theorem c637trlr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trlr.values = true := by
  decide +kernel
theorem c637trl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c637trll c637trlr (by decide +kernel) c637trll_closed c637trlr_closed
theorem c637trrl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trrl.values = true := by
  decide +kernel
theorem c637trrr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trrr.values = true := by
  decide +kernel
theorem c637trr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c637trrl c637trrr (by decide +kernel) c637trrl_closed c637trrr_closed
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c637trl c637trr (by decide +kernel) c637trl_closed c637trr_closed
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 742395277
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3033ccc0f2f00f833f3f03f7f0cc00304330c000c330303c3300332
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 745443277
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccc0f2f00f80cf3cc00400c1000c0330c3c3300332
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 751851277
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30032300c830cd3c33000c1cc334f00cfc030c00c000c0f030cc030330c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3ccfcff0f3cc3ccf0f3033ccc0f3f03cfc03e00cc8c0f2cc0cc30f3
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 751859277
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc334c03200304c00d0c334330c3c330f00c000c0f030fc0330001
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf0f3fc3cc0cf3cc0cc30f300cc8c0f2f00fb30f3
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 751867277
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3033cc33f3f00f8c0f2300fb3033cc33400c10c334330c000c0f0303c3300332
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 751891277
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdcc330f0cc00307c30c0cc30030c000c0f03030c3030cc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf33f300fccc3f3f0fcfc03ecc0ccc0f2003cb00f2300f80cf3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
