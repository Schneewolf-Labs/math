import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c507M : Machine 4 := unpackMachine4 5551361577
noncomputable def c507tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb26d28b6291cab4a2d8a472acd8b62900024a2d8a4226d28b6290002362d8a4226cd8b6290000362d180000000006000001a2d1800008001a292c9b362d8a4
noncomputable def c507tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c004aaa00000003201729d28b6aa08970012aa8b25c004aaa1ca7362daa8225d28b6aa0897362daa8b26c004a291cab00128a4b25cd8b6aa2c974a2daa8
noncomputable def c507tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591363385508) c507tlll c507tllr
noncomputable def c507tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x800012380021a2d48e55920956ce52e50255b3953940956ce54e545b5b3901120956ce5564c5b5b39011316d6ce5364c5b5b394b9516d6ce53648255b39
noncomputable def c507tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b4a2d4d6b26d28b535889b362d4d6b26cd8b5359cab362d4d6226c68b535ac9b1a2d4d6000928b523800000d1692000116c5a49cab1a2d4d6
noncomputable def c507tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 593679502) c507tlrl c507tlrr
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73019905) c507tll c507tlr
noncomputable def c507trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55920945b692e502516da539516c5b6804482516da4d920945b69364c5b16da559316c5b69cab00124d6226c004935ac9b00124d6011316c5b692e545b16da
noncomputable def c507trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x559316c5cdd2e545b173753940345cdc044c5b17374d9316c5cdd36480d173755920345cdd4e5000091b01120000c0d2e5000091b01120345cdd2e500d1737
noncomputable def c507trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435863684826) c507trll c507trlr
noncomputable def c507trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c68b551c897362d547729c001951c8971a2d547b25c68b551d4e50251737225c001951d564825173701120945cdd36482517374b940945cdec970006547
noncomputable def c507trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12e5000094b5394000252dca700125474d92000252d564800094b729d28b551c8970012547729cd8b551c8974a2d547b25d28b551ec970012547
noncomputable def c507trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3064247539015) c507trrl c507trrr
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435934332727) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970125591766) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a316c4068ca2d6c5a68b40030000), (unpackWindows 13 3 5 0x3956b26c44d9ca7592e225ca7292e52ac94d9202240020000), c507t⟩
theorem c507tlll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlll.values = true := by
  decide +kernel
theorem c507tllr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tllr.values = true := by
  decide +kernel
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591363385508) c507tlll c507tllr (by decide +kernel) c507tlll_closed c507tllr_closed
theorem c507tlrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrl.values = true := by
  decide +kernel
theorem c507tlrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrr.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 593679502) c507tlrl c507tlrr (by decide +kernel) c507tlrl_closed c507tlrr_closed
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73019905) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trll.values = true := by
  decide +kernel
theorem c507trlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trlr.values = true := by
  decide +kernel
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435863684826) c507trll c507trlr (by decide +kernel) c507trll_closed c507trlr_closed
theorem c507trrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrl.values = true := by
  decide +kernel
theorem c507trrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrr.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3064247539015) c507trrl c507trrr (by decide +kernel) c507trrl_closed c507trrr_closed
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435934332727) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970125591766) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 17071361577
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef0fbc3203043c103cbc3c33f003c00c03f030f3cfc
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe300c3fe33fbcfe3ffbc03
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 18351361577
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83c103c803e30f3c3c00c03f000f00c1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3ff3f83fe300fc3f
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 2991521577
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f0400c1c0307003c000c0003c30004c0c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03f00fe303f83003000fb003e003cb00f2303c800fe
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 18351521577
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc03e03f8c0303043c100c003c30f00f2
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 431841577
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0cf030cf8c03330c0c103c803c00c03300cf003e
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 428801597
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c33e300cf030cf00c100c033000f003e
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1775377217
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c000100c303003c00c1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300c03e003700d00cb03e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14575377217
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c3c3003c0001
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe300c032003700d333403e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 1775385217
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070f000c303003c00c1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe300c03e003700d00cb03e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 14575385217
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070f000c3c3003c00c1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe300c03ec034ccd00cb03e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1775393217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc1c3c000100c303003c3001
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0fe000cc0300fb03e003700d00c80fe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 14575393217
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100343c103070c1cf070f00007c3000c0c3003c3001
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fcc3f000cc0300fc03e03f8ccd03370cd00cb0fe
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 494617237
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c04001c004c3000c30303030c01
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e300c0f2c3c803ec334032003700d0337032
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 494617257
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c0c303030c01
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0f2c3c803ec334032003700d0337032
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 494617277
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c0c303030c01
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0f2c3c803ec334032003700d0337032
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 494617297
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f01000700100c0c303030c01
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f0f200fb00300cb032c0340cdc3340f2
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 494617337
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e300c03200340cd03c80010c0400c00c0c3030300c1
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 494617457
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc07c010c07301000700100c0c3030f0c01
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300f03203cb0f203370cdc30400dc034032
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 494617477
noncomputable def c526tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada769b8042a01da6e2abad9d69b8042b675a6e010a8000da000000000602ab38000180aaea0001632aba80769b8
noncomputable def c526tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118811042b69d973010a80005ec0000000c80410ad9d65ccaaea01d973010a80765ccaaeb6759732abada765cc
noncomputable def c526tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71632906680) c526tlll c526tllr
noncomputable def c526tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59d6841aaeb69d9cb410ada7672d000800230d6abad9d672d8556000ec76aba807672d042a01d9cb410ad9d672d
noncomputable def c526tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d573b3ad56155baceb550020eb3ad540080eceb5500000dda1057558eceb5585563b3ad55755baceb55
noncomputable def c526tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94857281) c526tlrl c526tlrr
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603499211549) c526tll c526tlr
noncomputable def c526trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2155ced3b558556eb4ed540083ad3b555d573b4ed540080ed3b5500213b3ad557558ed3b5585563b4ed55755bad3b55
noncomputable def c526trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x85563b3ab6a1558003ada5d563b3ab68002000068e0020006ed55755800038285560000e097558003ada
noncomputable def c526trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230139733) c526trll c526trlr
noncomputable def c526trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80ed3ada00213b3ab697558ed3ada85563b4eb69755ceceada5d56eb3ab6a155baceada0020eb3ab6a155ceceada
noncomputable def c526trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000100c008001bada00200022b8a155ced3ada8556eb4eb680083ad3ada5d573b4eb680084ed3ada
noncomputable def c526trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603560880858) c526trrl c526trrr
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163010266) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776599381) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1bb4ed675803b4ed375a63b4e7673ace1d9c00200018000), (unpackWindows 7 3 5 0x856aba80108556baac0020000), c526t⟩
theorem c526tlll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlll.values = true := by
  decide +kernel
theorem c526tllr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tllr.values = true := by
  decide +kernel
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71632906680) c526tlll c526tllr (by decide +kernel) c526tlll_closed c526tllr_closed
theorem c526tlrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrl.values = true := by
  decide +kernel
theorem c526tlrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrr.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94857281) c526tlrl c526tlrr (by decide +kernel) c526tlrl_closed c526tlrr_closed
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603499211549) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trll.values = true := by
  decide +kernel
theorem c526trlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trlr.values = true := by
  decide +kernel
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230139733) c526trll c526trlr (by decide +kernel) c526trll_closed c526trlr_closed
theorem c526trrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrl.values = true := by
  decide +kernel
theorem c526trrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrr.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603560880858) c526trrl c526trrr (by decide +kernel) c526trrl_closed c526trrr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163010266) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776599381) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 494617497
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc0303c80cd00c803e00343010304c3c00c0c300004c0d
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 14575417217
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34030d0030400010300403c13cfc00cf03f3c000f0000c0f0303c3c0fff0
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc3003003f80cfe0c0fc033203cc83fcd0c33433cd000c8003e
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 3055425217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf04c001000c000f0303c000c1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03c30030c03c00fe000cb0032000f8c0fe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 4335425217
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3403c10003403cd033c03ff0000c000f00c3c000c1
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0cfe0c00c300f33fc8003e300c80f3230fc800fe
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 5615425217
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd000c8000d0030403c100f343ff00c00430f0000c000f0033c03f01
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3f0f0c00cc3c333f0c00fe033f8cff203cc8c3f2000f8c003
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 14575425217
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f0f03f3c0f3f03ccc0ff30000c0f0303f0c000f0
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0c3343ccd0cf34030d00f04000d030340f0d
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03003f80cfe0c00c033e030c8003e030f80f3e
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0c0fc3c3f0ccfc33c30fc0c30c30f30c3fc3
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 15855425217
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x899e570751000995c2974044af2bd4d0008001a894044832bd4d22660019d44899e5795b80000000c804000428d180000000006000001a8d180226600656e000051a3201
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b832b86b012ebcae1ac04480d49b74cdcbcaf30804480003030112b8526dd3370000c9a000995eae9800000d469200086a35238002428d48e0000b851a49337032bcc2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x195e400cae1401a995c21469a8d5e560cac0030000), (unpackWindows 4 3 5 0x226602240020000), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 18415425217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f00f80fe300c00d30340c100c00f00f04032
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 494633217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1003430d33c0ff000c0c303cc0001
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c3033c0ccc30cf800300c833200f8c03
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 1775433217
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3430c100f040001000c0c030003c000c1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c3003cc00c00fe000c8003e300f80003
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 14575433217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xd0030403c1000043ff03ffc00c010cfc00cf00f3c000f0000c0f0300c3c0f3f0
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f00cfc0f3f03c0c00030c00c303f003f80f32000f83fcd00f340fcd000c80cfe
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 495929257
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf403dc0f40c1cc04f01c3070013330fcc3fc003030c0cf03030301
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0c300f8c03c30c3f203cb0f2cff40fdc3f43fd00cb3f2
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 495449277
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c1c304c0c00c0c3033c0ccc
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0fb3fd03f70fd0ff7032
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 495929277
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf70c100f703d3030ccc00c0c3033c00c1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc300fb03e300f3fd03f70fd0ff7032
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 495449457
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010307c3c33f3cfc33c3cf000c0c30f0c0c3c
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fffdc0c803ef3f43fdf0f40fd33f4ffd
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 495929457
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3df0f7c0133f3cfc0307cf030f3c3000c0c3033c3c3c
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c03efff7032300fcfd0ff40fd3cf7f3d33f4ffd
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 3052889537
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f00ff00ffc003f0000c03030cc0c033f0
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff333fc03ff0c3fc003f0c0fccc3f033fc
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff400fd303f4003dcfff000c103f04c03d
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3c0ffe33ff4003e00ff83003
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4332889537
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x800267508b700099d45b9b34cf6e1ae68133db8011734cf6e1ae6cd33db8011604cf6e16eb8000c986bae00032600004d33890000000006000000133890012e00032616e68133db8
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aebcd334ec0000000c80404bcd334ec5bae04cd3b1aeb81334ec5baf34cd3b16ea80004e46baa0001391cd726699dc000899a67708b726699dc012a000139004b81334ec
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981859011028) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cd700006a622dc04cda98002000058e22dc0066b75cd70019add22dc0001a988b7267bbb5735c99eeed48b70006bb50008001aeb4002267bbad735c001aed40020019add
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e6a66974f6b9a99a5d3dae6800974f01160025d3d6e6800974f011699a5d3c04580003035b9a0000c0c00201335c622dd34cda99cd74d336a6000934cd719ae68000303
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1981860230822) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40309249) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d33026699a40048000), (unpackWindows 7 3 5 0xe6b88b735cd5b9a022c0020000), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981859011028) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1981860230822) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40309249) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15852889537
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff00ffc0fff0f3fcfc3f033fcfcff000fc0c0f3f03c00fc000300c0c3f03003fc0f0fc
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33ff03ff8003e00ff830033cff400fd3c3f4003d003040fc13c0f4fffd
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 17132889537
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16f68133ebc7b5fdbf6ed00458133ebc7b5e99f6ed000276fdbac22de99f6ed08b7f6fdbb46bf2000366004c8000d985bf200036600004fb789000000000600000013389000017ede240002267dbac
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc80400026712015bea00013b1ed780099d4012a00013b1afa80004ec000800267516f6dfb7ebc6bdb7edfaf1af6cfb7ebc01173edfaf16f6cfb7ebc01177edfaf08b780099d4
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852876996284) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8b7cfb76f622de04cdbd9ed781336f600093edd719ed780006a6000804cd7180025fb75c6000800016388b7801bae57b5e006eb95ed78006cb50008001b2b48b78006cb50008006eb948b780006a6
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5bdbdbf5f7daf6f6fd7df6bda99f5f7c045a67d7df5bda99f5f7c045f6fd7df5bda0025f3daf6800030301160025f3c045800030322df7eddbd9ed7dfb76f65bda0000c0daf680097cf
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119515731702) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124719617) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1dbf533edfb79f6e04cc0048000), (unpackWindows 7 3 5 0xf6bc8b7b5ed5bda022c0020000), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852876996284) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 2) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119515731702) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 2) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124719617) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 8172889597
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc0304c3c3cf0cfc3cc0cf000c0c300cc0ff0
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf03330cfc300f833e0cf40fd0ff4c03
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 495457217
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300f03200f8ffdf3f43fdfff7c3d030403d300403033c3cf0f004cfd
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 495937217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300fb33dc0cb03ec0f4cc100f40c100c0c01c30433d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 493865577
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330cc033c0c03e0308cc20cf8c0200f433d0cf00300cc003c0304f02
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 493865597
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02030403d0cf433c00c033000f0301
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03030c33e0308cc200f8c03
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 495465337
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803d0cf43cc00c033003300c1
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf03330c33e33c8ff200f8c03
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 8175945217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc803d00c0330030433d
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3033cf0300f833e300ccc3
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1772929257
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b955f543cc2e557d50f08b900d543c22e557c5a830b955f16a0c2e403550f30b90000b9822e40345a8000055f57900000000060000000d579022e40002e630b900d16a0
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30bc1aafaad0008fabeab40021aafaad22f0001aab70bc0006aad22f06abeab40001aaf2010000fabc805785d5f57e05e160355f80045d5f57e00000000c8040020006aad
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18657138656) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bc00d15b6c2f003456d97243eaf8d55c90001a3557241aaf8d500080001639785be2dc490116005f1257859a2dc49c2f0fabeab40459a2dc490116f8b71257858017c49
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x459aaf9570116fabe55d785beaf9475e16001a51d7859aaf9470116001a55f0bc00005de01160000c0c00255f55bec2f157c56d800200d55be22f000017797858000303
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600311797174) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600287410861) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea0356af880d17d5e6abc0030000), (unpackWindows 8 3 5 0xc2f045e30b911725e16022c0020000), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18657138656) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600311797174) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600287410861) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 1772929297
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8220034d0f08b800d343c22e137cdec18b84df37b0b2e137cdec08b80000a9862e00002a600004df37900000000060000000d379082200002a620884df37b0
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d96034df611044df37d80116034df620c580d37d84596034df62cb84df343c4410034df608b84df343cb2e0034d0f20884df343c62e137cd0f170400d37d8
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698660430908) c555tlll c555tllr
noncomputable def c555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb2e069bd8860883e6f621822069bd8848b81a6f62162e069bd8840000003201000069bc805165cdf37d8011737cdf620c5cdf37d85d9737cdf600003e6f201
noncomputable def c555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x822c69be6b48bb1a6f9ad000869be6b51061a6f9ad5c1869be6b48bb00069ad62ec001a6b400200069ad62e0f9bd886cb83e6f621822c001a6b6cbb00069ad
noncomputable def c555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599213405729) c555tlrl c555tlrr
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1581703444440) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116f9bed060c5be6fb41b2ecf9be6b51043e6fb415c10f9bed0608b3e6f9ad22ecf9be6b51063e6f9adb2ec69be6b40023e6f9ad5c18f9be6b58bb3e6f9ad
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x441937cd6f97064df35be4418034d6f970600d35be000937cd6fa0c58015b41000800016397040015b415d96f9bed051040015b4101160056d0400200d35be
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1195542772545) c555trll c555trlr
noncomputable def c555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c10001a13c045800684f45960000c0d76580003034410001a13c8bb00005d662ec000175acbb4df35be22ed37cd6f98bb4df35be822c00017580458000303
noncomputable def c555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4596f9be13d765be6f84f5c10f9be13c045be6f84f8316f9be13d1659a6f84f5d9669be13c0459a6f84f441069be13d7041a6f84f831669be13d1043e6f84f
noncomputable def c555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252039284815) c555trrl c555trrr
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2236417521086) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1699492592045) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f980d37cde69bc0030000), (unpackWindows 18 3 5 0x2cbb317622ed045acb8317022e10441706220c5d968b2e0c5808b5c1088200020000), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698660430908) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrl.values = true := by
  decide +kernel
theorem c555tlrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrr.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599213405729) c555tlrl c555tlrr (by decide +kernel) c555tlrl_closed c555tlrr_closed
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1581703444440) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1195542772545) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrl.values = true := by
  decide +kernel
theorem c555trrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrr.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252039284815) c555trrl c555trrr (by decide +kernel) c555trrl_closed c555trrr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2236417521086) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1699492592045) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 1772929397
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc0ff003c30f000c3030ccc0cf0
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f070c1c3333cc0304cc1
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f833eccf80fecff403e0cf733d0ff703e
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccc3cff8c033c0cfc3
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1772929457
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfabc8040020006aad01160355f80000000320100006abc8048b900d16a422e40345ad000055f57900000000060000000d579022e40002e608b900d54bc
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116001a55c0459aaf95722f0000177804580003035e160000c0c002000058e000803556f80458017c4900086abeab572680068c55c92001a35400255f55be
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600221706925) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55f501aa6abc0030000), (unpackWindows 5 3 5 0x117822e4022c0020000), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600221706925) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 1772929477
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f4001aab40021aafaad0000fabc804000000320100006abc8040020006aad22e403552f08b903156a422e40c55ad000055f57900000000060000000d579022e40002e6004580d57e8
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1166abe55e4d88000c639262000306c04580003035e960000c0c04580069575c9a006235800255f55be5c92001a358002000058e5c9a0062b140458017d49000803556f88bd00005de
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590345960133) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xc55f501aa6abc0030000), (unpackWindows 7 3 5 0x45e88b92e4d0116b9240020000), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590345960133) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 1772929597
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f03f0cfc0ff003c30f000c3030ccc0cf0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f073c13f070c1c3f33fc0304cc1
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f833eccf80fecff403e0cf733d0ff703e
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccc3cff8c033c0cfc3
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 3053089217
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd000b0fe
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 3053249217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c30700103043c13fc03f0cfc30f000c00f033c0001
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f800200f83fdc0f70fdcff70fe
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 3053409217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd000b0fe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 3053569217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c30700103043c13fc03f0cfc30f000c00f033c0001
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300f3fe000cc0fc3f803e03fb3fdc3f43fd00083fe
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 3053889217
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c3070010304cc1cfc0cf00fc00f000c3030c3c0ff0
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcffb0fe0ff8c03c0f800200f83fdc0f70fdcff40fe
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 3054049217
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf04fc1c30700103043c13fc03f0cfc30f000c00f033c0001
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f800200f83fdc0f70fdcff70fe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 3054209217
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcffb0fe0ff8c03c0f8c0200f80020ff73fdc0080fe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 3054369217
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf73c13f070c130040c10f04001cfc0ff033c003003c30f00fc3001
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f003cff8003300f0fe00f80fe000b0fd0ff73fdc0083fe
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 3054689217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c30700103043c1cfc0cf00fc00f000c0c30c3c0ff0
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f803200f83fd03f70fdcff70fe
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 3054849217
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcf04fc1c304c0103043c13fc03f0cfc30f000c00f033c3001
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03fb03200fb3fdc3f43fd00cb0fe
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 3055009217
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c100f0703c130f04c0010030700f0000c000f0303c300c1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f300fc03f8c0fe0c00ff032000f83032c00f700323c0c800fe
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30ccc00), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 3055169217
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 3055489217
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 3055649217
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c3001
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 3055809217
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f403dc0f73c1c3043c13f07001cfc0ff033c003003c30f00fc00c1
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f3fec3f83fe300c03ecfc8ff2c3cb3fd00c80f20fc80fe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 3055969217
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c04ff0c00430133c03f000c00f0c3c33f0
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff433dccf70fd3f0403dc3043c1cf0703d
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fecff833e03fb0fe0fcb3f20cc80f2c3c803e
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f330c3c33c0c0c3c30f3c3
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 4333089217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc100f43c103070c1cf043f0cfc30f000c00f033c0ff0
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb0020ff73fd00fb0fe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 4333249217
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0403d0f040c1c3073c13fc03f0cfc30f000c00f033c0001
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3fecff8c0f03f803ec0f80020ff73fdc00b0fe
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 4333409217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703dcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc030ffb3fe303f03e03fb002cff400200fb0fe
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
