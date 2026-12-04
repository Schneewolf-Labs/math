import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c516M : Machine 4 := unpackMachine4 719019357
noncomputable def c516tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c516tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccccfc3030cccc333330c0f0333c0c0cc303f0c
noncomputable def c516tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c516tlll c516tllr
noncomputable def c516tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f304f0c1033043cc1cff3000c10cf3333cc0ff3030c1
noncomputable def c516tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3df00f40c3d330f4003d3cf043fc13ff04c03d
noncomputable def c516tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c516tlrl c516tlrr
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c516tll c516tlr
noncomputable def c516trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff7c0fd333f7ccfd33cf7cf3d30cf7c33d03cf4c0fd
noncomputable def c516trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e3c038fc0e00c3830f233ff7cffd00cc83cf2
noncomputable def c516trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c516trll c516trlr
noncomputable def c516trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f0ccfcf33003cfc03303c383f0e3fc3bcc33
noncomputable def c516trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f0fcc0ff333fcc03f3033ccccf3f33ccc3f3
noncomputable def c516trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c516trrl c516trrr
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xf0fc300), c516t⟩
theorem c516tlll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlll.values = true := by
  decide +kernel
theorem c516tllr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tllr.values = true := by
  decide +kernel
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c516tlll c516tllr (by decide +kernel) c516tlll_closed c516tllr_closed
theorem c516tlrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrl.values = true := by
  decide +kernel
theorem c516tlrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlrr.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c516tlrl c516tlrr (by decide +kernel) c516tlrl_closed c516tlrr_closed
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trll.values = true := by
  decide +kernel
theorem c516trlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trlr.values = true := by
  decide +kernel
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c516trll c516trlr (by decide +kernel) c516trll_closed c516trlr_closed
theorem c516trrl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrl.values = true := by
  decide +kernel
theorem c516trrr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trrr.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c516trrl c516trrr (by decide +kernel) c516trrl_closed c516trrr_closed
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 719019477
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc8c332f03f4f3c1303f403320cf0400c1c030430fc000c33030cc3f333c1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcfc0330fc3b3f0e00fcf0f0e33c38f00e0c3cb30f203c3bcf0e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1999027217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333fcbff2f3c83f2cfcbc0e
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 3279027217
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c3200cb032f0cb0c103f400100c0c3003070fd
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef33b3f23fcbcf2fcc8cf20fcbff2
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 4559027217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc80fdc3f40c100c0c30c304032
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 5839027217
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce00cf033ffcbc0e0fcb3f23fc8cce
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 8399027217
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201000f2633300003e64ccc0000ecccb360003818ccc000000000601ea480001803bf60033300003b18ccc0
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de0001438000333538200012cd4e080778199aed00012666a740006659a9d3bd4000fa940000064382
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52009629) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fb8000060f000f9966158efd80038763bd4000120c003b19985601de01f76a8003b335b3e000e0666158003c999856
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e0ccc999c078498c66701e1993199c078018c66701ecc66655c07b499995701e0003199c078318c667
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33019238743) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538322) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xccb326658cc8199666599324c6318c031800300018000), (unpackWindows 5 3 5 0x1dfb01de77a80038000), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52009629) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33019238743) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538322) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 9679027217
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332c3f43323cc80c1c304c0100c0c30f0040fd
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03fccef038cce00cc00ec038ff20fcb3f2ffc8c0e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 10959027217
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c3040fd00c0c3003070fd
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 12239027217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb3323ccbf323ff7ffdf3f43fdcff4332
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0cc3cecf38fcef038ccecfc8ff2ffcbcce
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ccff33f0cc333cccf00f
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 14799027217
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2f3c83f2cfcbc0e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 16079027217
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf20ccb3323ccb0c103f4c0100c0c3003070fd
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f333bcce00cc00ec038ff20fcb3f2ffcbc0e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 17359027217
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c3040fd00c0c3003070fd
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 18639027217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c8f320ccb332fcc8cfd03f70fd030403030c3c30c307cfd
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffc33c0ccc33c0fcfce0f3b3ce3338ff2ffcbc0ef33bfce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 21199027217
noncomputable def c530tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc000c103fc03ff03ffc033f03cfc0f0f0000c33030fc3c3f3f0
noncomputable def c530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320c3c8fffdffff40332fcff40ffdf03f433fd3cff43ffd
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c530tll c530tlr
noncomputable def c530trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce0ff3bf0ce0cf38f3ce0ffc8f00e3cfcbf3f203fc8f0ce
noncomputable def c530trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3ffcc3fff0ffc0fff303ffc0fffff3bc033f00fc03ff
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c530t⟩
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  decide +kernel
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 23759027217
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3040fd00c0c3003070fd
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2f3c83f2cfcbc0e
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 719035237
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f3cbc0e3ccbf3233cb033
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 719035257
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80fdc30703dc3f7cccc007c0c00c0c3033300c1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcfcf2f03bf32ccc8f3233cb033
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 719035277
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc80fdc3f4332f3300c100c0c3033330c1
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f03803333cbcf2c03b033
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 719035337
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1bcb0d96c0000000c804078e1b2c5c8a9ed961b400788072c5c3c6e000e5b00038e58a44000ed9629100006294180000000006022a4800018000012c528722a78e586d0
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e386eeeacf154b147d3000f4a0e248f15000048301e201eeeac078800050e01e38a5143800000643823c54000f694f154b0ddbd00014190e080038003892
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86520321) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b2c0e5896298a530d90072961b4a0c0018000), (unpackWindows 4 3 5 0x1e278a80038000), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86520321) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 719035377
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2cccb0fd0cc8f32c307ccc0304c0c00c0c3033300fd
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f300ccf0efc3830ec03bc0ecc3b033
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 719035477
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80fdc3f4332f3f00c100c0c3033f30c1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc0efcc8cf2f3cb033
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 782883217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f0380330038cf2f3cb00e3cc8332ccc80c100c0c01c307f32
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 846883217
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cccf23ccbf32f3cbc320ccb0c100c00c130cb332
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 910883217
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfc0e33cbcf2c0cf3323ccb0c100c00c10ccbf32
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 1038891237
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340c1c3043cd00300cc00c0cf0f3c30cc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32ff34332cccbf32
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1038891257
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370c100343cd03330cc00c0cf0f3c00c1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32ff34332cccbf32
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1038891337
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334cfcc00304cccc03c30c0cc30f30fff03f3c0f3f00fcc00030030c033303c3c0030c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfccf3f0fcfcf33f30cfc333f03ccff0e3f038f30e0f3c83fcd00cc830f23c03bc033
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 1038891377
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf320cc8f3233c8fcd03043cd033003033c3cf0c333fcd
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 1038891437
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd03040fcc3f30c1c0f3cf000f3c3000c0c3033c0c3c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cccf23ccbf32f3cbfcd0ccb3cdf3343cd3f37332
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 1038891477
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370c10f373cd03f30fc00c0cf0f3c00c1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3c8c0ef03bf320ccb3323cc8cf2
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 1038899217
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340c1c307cf000c0cf0000400d
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b033fcc8cf2f3c8332ccc8c3200cb032f0c8f32
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 2318907217
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd3f37fcd03070c100c0cf0f3c03cd
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0cec0cfcf23ccbf3233cbc0e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 15118907217
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f04c3c10030700c100f0700f03c3c33030000c03030003c3f0f0
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccbc332fcf340332c0cc833cdccf34c0cd0033700cdf0334f3cd
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc8f3f20c3cb30f20cfcb3f323fccbcf32c3cc8cf320fccbff32
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fff0ce000cfc0333033bc0ce0003b000e3c038f0ce
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 1038931337
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c10cf343fcd3f3c0fff0000c00c303c3c00f0c
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f30cfcf33f0fccff0e0f3c8f00e3f03bc033
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 1038931437
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf340f3c003040cc10cfc03ff0000c00f303c3c0fff0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff33fc3bc033f0fcc3cf20ff3403320c3c8f00e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 1038931557
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fcfc033f0fccf00e0c3c83cf23fc383fcd0330433cd03cf000303c3c0fff0003040332
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 1038931577
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd0ff3400c10330433cd0ffc0fff0000c00f303c3c00f3c
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff3f3fcfc03330fcfc3f33c0383f0e0c3c80cf20f3c8ff0e
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 2318939217
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1efa813383501db08420f4003c21083500010842074000267081d000e04ce0d400000032010001084080407680099a800000000601eab00001807d5a00266a00004e10201
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da0001439f56800050e7bd4000f164000006438200010810e09ef7ce1083d6bde99c2154ed7ce1083d6bdf08420f5ef7c21083d6bdf38420f5ef7a670855
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019989788733) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6bdf3841f09ef7ce107c27bdf0841f08076ce107c23b5f3841f08076c2107c23b5f0841f09af78078aaa000f0841a48003ce106927bde01e2aa9af7c2107c2
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab54000120def50000b277bde0025539efa80036e23b54000120daf781337c27bde04cdf09ef7a6707c23b5e99c1f09af7a6707c23b5e04cdf09af7800954e
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31849908162) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cd3384e10842000240018000), (unpackWindows 9 3 5 0x3df57bded7bced7bead01daf7a80038000), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019989788733) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31849908162) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15118939217
noncomputable def c555tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aba01c63e26ae8e318f86ce71f3f362739c7cfcd89aba000e3e1b398fcfcd89ce63f3f3600768009ca8000000006026ae80001803b663f3f360ed9c7cfcd8
noncomputable def c555tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ce718fb4a6739c63ed299ce601fb4a5b398e3ed299ce638fb4a40006694a1d00009cd287400066942010000000c804000529420100014a52875b39807ed29
noncomputable def c555tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658255706360) c555tlll c555tllr
noncomputable def c555tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ce79a52934076bf34a4d01db9a52934ed9e694a4d6ce79a52934ed9d294a4d6ce74a529340038139a35000f9a528d4003bf34a3501db4a52936739d294a4d
noncomputable def c555tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27354631f7500000190e0a7350003f759cd401c7dd67350e31f753b67e7e6935b39f9f9a4d6ce6fcd2936739bf34a4d01dbe7e6936739f9f9a4d
noncomputable def c555tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020523661901) c555tlrl c555tlrr
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1026116149) c555tll c555tlr
noncomputable def c555trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1db4a52748ed9d2949d23b671f6ad39b39c7dab4e9ce71f6ad38ed98fdab4e6ce63f6ad38003d29469201da00014380038003692000f9a51a4a7398fdab4e
noncomputable def c555trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76bf349d23b66fcd2748ed9a7349d26ce69cd274a739a7349d26ce79a5274a739e6949d29ce74a52748076e6949d23b679a52748076a7349d2
noncomputable def c555trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870947502546) c555trll c555trlr
noncomputable def c555trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ce63f3d599b39c7cf5666ce6002559a73980095666ce63f3d598ed9f9f99d26ce7e7e6749b3981399d29ce6fcd2748ed981399d29ce604e674a739f9f99d2
noncomputable def c555trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b3b463e7eb9ced18f9fae73b007e7eb6cec38f9fae73b0e3e7eb9cd438fbafe735463eebf3b54000120e7350000ea79cd401fbafdb3b007e7eb
noncomputable def c555trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695569929574) c555trrl c555trrr
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870927186386) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86524802) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x463e1c7c01fbcfc81397e689cd334a52948c6238c4038c7cf1f9e00240018000), (unpackWindows 7 3 5 0x139cdb399db301db39a80038000), c555t⟩
theorem c555tlll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlll.values = true := by
  decide +kernel
theorem c555tllr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tllr.values = true := by
  decide +kernel
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658255706360) c555tlll c555tllr (by decide +kernel) c555tlll_closed c555tllr_closed
theorem c555tlrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrl.values = true := by
  decide +kernel
theorem c555tlrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlrr.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020523661901) c555tlrl c555tlrr (by decide +kernel) c555tlrl_closed c555tlrr_closed
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1026116149) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trll.values = true := by
  decide +kernel
theorem c555trlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trlr.values = true := by
  decide +kernel
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870947502546) c555trll c555trlr (by decide +kernel) c555trll_closed c555trlr_closed
theorem c555trrl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrl.values = true := by
  decide +kernel
theorem c555trrr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trrr.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695569929574) c555trrl c555trrr (by decide +kernel) c555trrl_closed c555trrr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870927186386) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86524802) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 3598955217
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3703c130f07c3c1c000400c1000c0f0f0fc3c003c1
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf32fc0c8033203ccb30323cf37f3cdf00c8f032
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00eccfc8f3f2fcfc830f2cfcc8ff32ffcc833f2
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f0fc3f3f0f3fc3c0f0ffc33bc033f003fcf0f
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4878955217
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3400c1000c0f0f0fc3c300c1
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8c332f0cc803320c0c8f032fc0cb0332
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc30cecc33bc3f200fcb03f230fc8f00e
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 8718955217
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c833cd0ff3403323f3c0fff0000c00c303c3c000c1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3ccfc3f3f3fcfc0333c038fc0e3fc3bcc33
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 9998955217
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c13007c013c04ff0ffc0cf000c00f0f3c0001
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230cbc320cc8fcdff37c0d0034c0d0f34032
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333f33bfce00ccc0ef03bff2f3c8ff2003bf0e
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcc3cf0ffc3cc0ff03c00fc3cf3f3c03c30f
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 11278955217
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c10f043cdf3c0ff000c00f033c3ff0
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c833200c8c32f0c8f32
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333ff38033c0cff0e0038c0ef03bcce
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3c3ff0fc33c30fc3cf3f3c03f30f
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 16398955217
noncomputable def c561tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0f0fc00ff0f3fc00cf0000c3c0f03c3c3ccf0
noncomputable def c561tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0403c10cf0730c1cc0073f01003073cc1
noncomputable def c561tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c561tlll c561tllr
noncomputable def c561tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3373f0dcc334ffc103f043fc1cff07300d
noncomputable def c561tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c80f320c3cb3fcdccf340fcd0ff340332
noncomputable def c561tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c561tlrl c561tlrr
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c561tll c561tlr
noncomputable def c561trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0e03c3bcf0e0fc3bcc0e0ffcbc00e3c03bc30e
noncomputable def c561trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc0f33c3ccf00333f338f3ce3ff3bc033
noncomputable def c561trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c561trll c561trlr
noncomputable def c561trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3f300fcf03f330fcc0ff3
noncomputable def c561trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3ff30ffc33f03cffc0ff
noncomputable def c561trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c561trrl c561trrr
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3f00), c561t⟩
theorem c561tlll_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlll.values = true := by
  decide +kernel
theorem c561tllr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tllr.values = true := by
  decide +kernel
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c561tlll c561tllr (by decide +kernel) c561tlll_closed c561tllr_closed
theorem c561tlrl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlrl.values = true := by
  decide +kernel
theorem c561tlrr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlrr.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c561tlrl c561tlrr (by decide +kernel) c561tlrl_closed c561tlrr_closed
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trll_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trll.values = true := by
  decide +kernel
theorem c561trlr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trlr.values = true := by
  decide +kernel
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c561trll c561trlr (by decide +kernel) c561trll_closed c561trlr_closed
theorem c561trrl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trrl.values = true := by
  decide +kernel
theorem c561trrr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trrr.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c561trrl c561trrr (by decide +kernel) c561trrl_closed c561trrr_closed
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17678955217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c833f2fc0cb30323c0c803323cf3433cdccf37f0f0000c0f0f000307f3cd
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc3f3f03cffcf3fcfcfff0cef00ccf00e3cfcbf3f23c33bc03f
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21518955217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc83cf20cfc80f320ff3403320c3c803c13ffc000c13f3c000303c3c00cf03cfc033cd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff33ffc3fff3cffc03f03cffc0fff0fccffcef00ccfcce3fc38f0ce3cf3bcff3
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 22798955217
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307ff00304cc1f3c03f000c00f033c0ff0
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fcdff343323337ccd3f07fc103343cd
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0330ccf333fc3bccef03830e3c3bfce
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f0fcf3f3c0ff33f
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 24078955217
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdffc00c10f07cf000c00f033c0ff0
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3fcbff23038cf2ff3433203cbcf2
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cc333cccfccefc380ce333bfce
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffff3fc3ff33f00ff03f0cfcf3f
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1038971237
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40c1c3043fdc030ccc00c0cf0f3c3ccc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32fff4332cccbf32
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 1038971257
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70c1c0040c1c0f4c0c3330cf000c0c30f3c3ccc
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cccf23ccbf32f3cbc320ccbffdcff4ffd30cb332
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 1038971337
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd0030433fd3cf30f0cc3f330ffcc0cc30fff003030fcf0000c0f0f03cfc03f0c
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00ccf30e3fc38f00e0c3c83cf23f03bcc33
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1038971357
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf2f03bffd0ff4ffd0cc8f3d030433d333003033c3cf0f333f3d
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1038971437
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f3cf000c3c3033c3c3c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccf2f03bffdf3f43fd3ff4332
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1038971457
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7cfcf0040c1f3c3c3c00c3c3033c0cfc
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333c8c0ef03bffdf3f43fd3ff4332
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1038971477
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cc3323ff7ffd33cbcfc0307cf000c0cf033f03fd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1038971557
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cc3323ff7ffd33cbcfc0307cf000c0cf033f03fd
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1038979217
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef0383323ff7ffd33cbcfdf0f4cfdf00403033c3cf003043fd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 2318987217
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fd3ff7ffd03070c100c0cf0f3c03fd
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfcf23ccbf3233cbc0e
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 15118987217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdc3f43fdcff40c1c304cf000c0c30f3c00fd
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce33cbcf2ccc8f32fcc8c0e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1039011237
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03bc0330cff403320c3c803cc03f30000c000c0f0f00033000c1
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1039011337
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff400c103304fff0000c00f303c3c00fcc
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfc033f0fccf00e00cc830f20f3c8ff0e
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 1039011437
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff3f03c3c3f0f0f0000c3f030fc3c3f0fc
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ef00cff3fd00cc830f2fc3f433fdffff000c13c3f4f3fd
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 2) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 2) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 1039011457
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03300cc830f23c03800c1000c0f0f003ff033fd
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 3599035217
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x93f357c500000190e09aab3f357bd000efcd62d5aab01357bd002404d5f1400000032010000fc8c8040768009aa80000000060000055f918001db57e6aa000381358b5
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed526afb673b559abed9ced526afcdb00009abf32c00066afccb3b559abf36ced5000048300009ac647c003800369201da0001438076d5f950e000efc8da4800066b191f
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105268098) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55f97e6a04d7357a6af0012fc8c0018000), (unpackWindows 4 3 5 0x1da76a80038000), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105268098) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 4879035217
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff4f3fdf0f0703c130f0433fdc0307f0f00030700f0000c000f03c3c003c1
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccb3f3233cc80f32c3ccbcf3230cc80332c0cc8f032c00c83032fc0cbc332
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f38c3cefc338f00e3c33803cefcfcb33f23cfcb30f2ffcc830f20cfc8000e
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3f00cf03f3fc00f000cfc0330033f0fcf
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
