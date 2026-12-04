import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1192M : Machine 4 := unpackMachine4 15413588487
noncomputable def c1192tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf03f3c0f0f0033c0ccf0003c0c0f00f000000003000fc000c3c0
noncomputable def c1192tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ccfcf33c3cc0cf3333cc00f3303ccfc330fcccff330c3cc
noncomputable def c1192tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1192tlll c1192tllr
noncomputable def c1192tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff31ffcc7cf310fcc73f3103cc70f31c00c730313c0c4cf31
noncomputable def c1192tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3d33cf4f03dfc0f40f3dc00f4303d3cfc7f3f1000f7303d
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1192tlrl c1192tlrr
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1192tll c1192tlr
noncomputable def c1192trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cbccf2f03c80cf2c33c800f2c03c8ff3d0fcf73f3dffcf4c0f2
noncomputable def c1192trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc3fbc0fe0c3fb30fe003fb00fecf3c8fcf2ff3c8c0fe
noncomputable def c1192trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1192trll c1192trlr
noncomputable def c1192trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ff3cfffcfef00fc303f0f3fb3cfec33f8ccfef33f8fcfe
noncomputable def c1192trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfff33ffc0ff033ff0cff003ff00ffcfcfcff3fffcfcc0ff
noncomputable def c1192trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16191) c1192trrl c1192trrr
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1192t⟩
theorem c1192tlll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlll.values = true := by
  decide +kernel
theorem c1192tllr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tllr.values = true := by
  decide +kernel
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1192tlll c1192tllr (by decide +kernel) c1192tlll_closed c1192tllr_closed
theorem c1192tlrl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlrl.values = true := by
  decide +kernel
theorem c1192tlrr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlrr.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1192tlrl c1192tlrr (by decide +kernel) c1192tlrl_closed c1192tlrr_closed
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trll.values = true := by
  decide +kernel
theorem c1192trlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trlr.values = true := by
  decide +kernel
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1192trll c1192trlr (by decide +kernel) c1192trll_closed c1192trlr_closed
theorem c1192trrl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trrl.values = true := by
  decide +kernel
theorem c1192trrr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trrr.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16191) c1192trrl c1192trrr (by decide +kernel) c1192trrl_closed c1192trrr_closed
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 15413588667
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe0c0fc003d3c0f400f200ff00031000003000fc000f031
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 15413588687
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc30ff3c0f400f20c3f800313c0c7f00000000300000ff0003d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 15416788407
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff4f03d3c3f403fd000c4f031000003000fc000003d
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fff8303f0cffc30fe3fff400f203fc833fe
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15419988407
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4c3df0f7cfd00c7c310000c00f00003d
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe30fccfff3f83fe0fc80fe33f8ffe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15551188407
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40fd33f43fd30f7c3100f7c000000c0000c7c3d
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0f0cc3f0ffc3fe3ff8cfe0fc80fef3fbffe
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15679188407
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3100f7c000000c0000c4c3d
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fc0ff0ffcffefffbcfe03f8cfe0ff83c3
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 15807188407
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff31030c4fc31000c7f3c0fff00f0310fc03fc0003c03f0000000030000f003ff00
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc03ff03f0c3cfe00ff8303f003c830fd0f3f4fc3d3c0f40c3d3fcf430fe
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 15999188407
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4f03d3f0c400313c0c4ff31fcf03fc00ffc03f0000000030000f003ffc0
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc03ff03f0c0c0303c0c303f00ff830fe0f3f83cfd3fcf430fd003c80003
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 16319188407
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdf0f4cfdf3f7c3100f7c000000c0000c4c3d
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccff0ffcffefffbcfe03f8cfe0ff83f3
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16575188407
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd03cbcfdf0f4cfd3ff7c3100f7c000000c0000c4c3d
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccff0ffcffefffbcfe03f8cfe0ff83f3
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 16728788407
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310f30000313c0c7f00000003c0000c00030c0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f33dfccf4033d000f4f03dfc0f4333d
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ceff3c830ce3c3380cf2003c8f0f2fc3c8fcf2
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f0ccfff0030f338fcceff338303f
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 16735188407
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032003cbf03d000f4f03d3c0c800313c0c4300000003c000fc003f031
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc033f3c0fff03f0ccfff0cefc00c30ce3c3cbf0f23c338303f
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 16763988407
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f200f4c3df0f403130c4c000003000f003c31
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffef00cc3ff3f83fef0f80fe33f8ffe
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 16767188407
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f7f031000f4f03dfc000003100003c0000c000f031
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3fffc3fbf003003c830fe3c3f8303f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 16770388407
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3cb0f233cbc03f0c803dc0f40310000c00c0c40f2
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 17026388447
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccf203cb0f2f3cb03dc0c403df0300003000c0c00c7c32
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 17026388527
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc03df0c80f23033c0c0000c000030031
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 17026388587
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc03f0c80f200fc03100f4c0c0000c00f030c32
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 17368788407
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4003100cc430c0000003000fc0003cc0
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8f032fc0c8f33dfc0f4033d0ccf7f33d
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1211tll c1211tlr
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfff03f0ccfff0333f33bfcce0c0fc0cce3c33bf0ceff3cbf0f2033c8fcf20c3383cce
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 17375188407
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c8f0f23c0cbf032003c8003d3c0f7f000000003000000c7f03d
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03f00cfc333ffc0cc303f0c338f0cefc338f03f
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 17403988407
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3df0c80f200c403d0000c00f000c3d
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 17407188407
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23c0f7f03d3c0c80031000003000fc000003d
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffc303f3c3fbf0fefc0cc03ff
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 17432788407
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc40031fc0c430c0000003000fc0003cc0
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbf33d3c0c8333d3c0f7f03d00cf4f33d
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33830ce3c338fcf23c3cbf0f2033cbfcf2
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f0ccfff0330f338fcceff338303f
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 17439188407
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c830f2fc0f4f032fc0cbf031000f7f000000003000000c4f03d
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0fc033f0ccfff0330c0fcf0cefc3c830cefc338f03f
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 17467988407
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8c3df0f7c3200c7c310000c00f00003d
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 17666388427
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4031c0c4ccc0000c00c033ccc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2f0c80f2c3cbcf2
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 17666388527
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d3c0c8ffcc3f330f3cc000c4330c0fc303c0000000300003030f0cc
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fff3f3fc3cffcf3fffcffc33fcccc00f23ccc8ff32fc0cfff33
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 17666388587
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3cbc33f0fc0f200f7c32f3300003000ccc00c4cf2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 17736788407
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2f0c8cfdf3f40f203f403dc0f40310000c00c0c70fd
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fffcef0cfc3fcf3bc0e0f38ff20fcb3f2ffc8fce
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 17759188407
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f2fc03833f2fc0c800f23cfc8f0fdfc3f40031000003000000f4f032
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff0fcfcff3fffcfcf03ffc0fff0333cf3bf3ce0c0fc0f3f
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 17768788407
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330fcffe03c83fefff8cfdf3f40310000c0000f7c32
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 17791188407
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f03ffc00f20cffbf033000f4f0fd000003000000c4f032
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 18040788407
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66f989d01de000aaa4000000228100000021a5400021b989d000a0001020efa800040800000000400ef500001009bd400004026fa8000408
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3810dcbe3be604372f8000010d3820000dcc4e080005f313827cdf9be6f3407780086d501de86e6f35f37a1b9bcd01df9be6f35f3780086d5
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145201957545) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef980087b79be60021edc07780005237cde000148c00380087b7000f7cdf2f8ef9df37cbe000edcdf2f8ef9b737cbe9be6dcdf2fa6f9df37cbe
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x77df379e77cdf7cde79df37810d9e701dedcde79df37b7379e73be79be5f7e6f9e6f97df000f9be5f1cef9a1b97df9be686e5f7c077810d9e7
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 974886855) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678315867326) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be50dcdf376e6e04340040000), (unpackWindows 6 3 5 0x26f99df37cde03bc0038000), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145201957545) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 974886855) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678315867326) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 18043988407
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f200f4c3df0f403130c4c000003000f003c31
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe33fbcfe3ff8c3f
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 18047188407
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c3fbf03d000f4f03d003c800313c0c4300000003c000fc003f031
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3fc03ff0cffff03f0c3fc303f3c00ff0033c0fcf0ff
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 18050388407
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2f00c03dc0f40310000c00c0c40f2
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 18306388447
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33c80f2c3cbcf200f4031c0c4c0c0000c00f03303d
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 18306388487
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb003f00c0310000c00303003d
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 18306388527
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f40f2f00cc0c0000c000030031
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 18306388547
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0310000c00303003d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 18306388587
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f000cc03f00c03100f400c0000c0030300f2
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 18306388727
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fc33003c00000c003c00fc0
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc0300f433d03cbf03
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 18306388787
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03cbc0330fc0310000c0030f003d
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 18389588407
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ff00c0f2033bf0330f403100f43000000c003c00f3d
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 18421588407
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40310cc403d33003c00000c003c00fc0
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc033cf40f203fbf03
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 18680788407
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cde000aab40000ab989d00019be62740778002aad000a0001020000000228100000000400ef580001009bd600004000000008695
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf5cdf2f80038055cbe3be601572fa6f98055cbe00000434e0800057313827cde2ae6f34077e6f9bcd7cdf9be6f340005f31382
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32089283533) c1238tll c1238tlr
noncomputable def c1238trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3be60009f5c00380087b7000e2ae5f1c003e6f97c79be77cdf2f9f37800058b9be75cdf2f8003df37cbe3be77cdf2f807780005a3
noncomputable def c1238trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cdf7cde79c077d7379e77cdf5cde79c077df379e79be79be5f7c07780559e73be62ae5f7e6f98ab97df3be79be5f7df3780559e7
noncomputable def c1238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678314772439) c1238trl c1238trr
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029138775230) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf22ae6f9bd73700aa00200010000), (unpackWindows 6 3 5 0x26f99df37cde03bc0038000), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32089283533) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238trl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trl.values = true := by
  decide +kernel
theorem c1238trr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trr.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678314772439) c1238trl c1238trr (by decide +kernel) c1238trl_closed c1238trr_closed
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029138775230) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 18683988407
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33fbc3d03c83f200c403d0000c00f000c3d
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff8ffefffbc3f
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 18687188407
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc3fbf03d003c830fe000c4003d000003000fc000f03d
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33fffc0fc30fffc0cc303f3c0fcf0ff
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 18712788407
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf4f33dfc0f4003d3c0f4033dfc0c43cc0000c7f0000000030000c3000331
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc333f3c3cffcce3c0ccfcf30f33bf0ce0333830ce003c80cf23c338fcce
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 18719188407
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc338f03dfc0f400f2000c7f031000003000fc000003d
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33f3c3cff0f3fc338f0330c3cc303f
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 18747988407
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203f8c3df0f40f200c7c310000c00f00003d
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 18751188407
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c80fef0f4cfd3ff7c3100f7c000000c0000c4c3d
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3ff3f83fef0cfc3f
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 18946388427
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fccf203cb0f2f3c803d00c70313330000300300cf33303d
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 18946388527
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf300c4ccc3f30f000000c000c3003d
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 18946388547
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf300f4fcc00c4f000000c00333033d
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 18946388587
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc403d0f30fcc00c4cc03f00f000000c000300ccc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcff3ffccc3ffccccf303cbc330ccfcf3
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 18946388727
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfc0ff0ffc33003c00000c003c00fc0
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc3300f433d03cbf33
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 18946388787
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff03c803100f4cfc0000c00f3f3c33
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 19029588407
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff330f3bc33f3ccffd00f4cfd3c00000300030000c40f2
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 19061588407
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc403d33003c00000c003c00fc0
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc333ff40f20ffbf33
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 19128788407
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78ef3bcd50001bcee674078813bcd58d6204ef354000000a79500000000400002800050800000008a0400001bb99d
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1ae779dc63c6a9de771ab1aa779dc6000f9de7718003800ddc60000053ce08000377338200019dcce08003a779dc6
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429054860501) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ef3b8cf3c6a0002edc003800a8bf000e06ee33eb1a8000ba73c6a002777ab1a8009dde8d6e000120c07880006ab
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2358e779aef01e29de6bbe358a779aef01e39de6bbe3588009aefac6a04ee39cf1aef3b8e7ac6bbcee39c078800daef
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037906983143) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962159541702) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6f3b037604ef3bca779001a00280048000), (unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429054860501) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037906983143) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962159541702) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 20738388567
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30ff33f330c33203cb03f00f40cc00c4f000000c00330033d
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 20674388587
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20c0c0310000c00033003d
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 21250388587
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03d03c833303300310000c00f030cf1
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 21314388587
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310330ccc00c40c00000c003c00cc0
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc3330cf40f233c8c3f
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 21378388587
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310330ccc00c40c00000c003c00cc0
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf30cf40f20cccc3f
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 23096788487
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20ff40f233c80310fc4ccc0000c003f3003d
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcffcffcc3ff0fcffe33f83fec0ff0ff
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 23096788667
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc3fefff80fe03cbc3ef3f8cfd0fc403d3ff00003000cfc00c4ffd
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 23096788687
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803d0ff40f23ff00310000c0033f03f1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f33f83fe3ffbc3f
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 24386388447
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c83c330fc0310000c00033003d
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 24386388687
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c83c330fc0310000c0003f003d
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 24520788407
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03383c330fc03d0000c0000c40f2
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 24552788407
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0fe0f0cc3f00f4c3d0000c0000c40f2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 25026388427
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc333300c0000c0000300cc
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803dc0f4031cf30fccff33031
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1266tll c1266tlr
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcccf2f3c83f33fcc0ff
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 25026388447
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03dc3f73fd3f300310000c00333003d
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3fc83f330fccff
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 25026388487
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccf2f3c80f200f703dc3c80313f33fcc33300003003c0cf333031
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fc0fcc3f3fcfcf30fcf3f3ffcc0ff
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 25026388687
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f300f40f23ff00003000cfc00c4c3f
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 25099988407
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f403dc0f4c3d00c70310000c00f003c31
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bcf2003b00e03cb0f23ff7ffd00c8cf2
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc330fcf3f3cf38fce333bcce0f3bfce
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 25131988407
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3f33fbcfe30fbc3e03f83fe
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 25160788407
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb3fd03c8cf200f703d0000c0000c70fd
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3f383f330fccff
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 25192788407
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0fccc3f00f7c3d0000c0000c40f2
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 25410388427
noncomputable def c1274tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc6b4aadf1131ad0000528c69aaadf110002c6b7c24000000004000028000508000aaadf0931a68000528
noncomputable def c1274tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1700557571b8d56f1d54d6355bc755358d000ad54c6b51adf110b8d000ad546e34002b550b8d56f1d54
noncomputable def c1274tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3412023016516) c1274tlll c1274tllr
noncomputable def c1274tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15bc665400056e92810000002a6575ac5e35d5cd6b0055757005c5e35d5cd37178d75700000002281
noncomputable def c1274tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6340029ba4b8d000a6e96e340029ba5b8d56f19b56e34002a6d758d000a9b52e355bc66d758d56f19b5
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793763686837) c1274tlrl c1274tlrr
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632469990748) c1274tll c1274tlr
noncomputable def c1274trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17178cdfab4dc01537ead6b0054dfa80005e333826e355bc5ba758d56f16e90000054ce0805c01537ea
noncomputable def c1274trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b00556efc05c0155bbfd3700556efc0000155b9fd6b178cdfa80002ab748300011add20c0005e35b9f
noncomputable def c1274trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3632567367658) c1274trll c1274trlr
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc6b51ade38c002c6b78e3c69b1ade38f1a6aab78e3d61f5bc6b3c002aab78e3c6b4aade38cb87d6f1acfd61e002ab3c003d6f1acf2e1e002ab3f4dc5e35bbfd6b178d6efc003800aacf6e1e002ab3db87d6f1acf
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24794848191) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793854809833) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11add55bde3502ab5bc40050000), (unpackWindows 10 3 5 0x31ad6b1a6e345c6b5ac69b801718d340028000), c1274t⟩
theorem c1274tlll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlll.values = true := by
  decide +kernel
theorem c1274tllr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tllr.values = true := by
  decide +kernel
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3412023016516) c1274tlll c1274tllr (by decide +kernel) c1274tlll_closed c1274tllr_closed
theorem c1274tlrl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlrl.values = true := by
  decide +kernel
theorem c1274tlrr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlrr.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793763686837) c1274tlrl c1274tlrr (by decide +kernel) c1274tlrl_closed c1274tlrr_closed
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632469990748) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trll.values = true := by
  decide +kernel
theorem c1274trlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trlr.values = true := by
  decide +kernel
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3632567367658) c1274trll c1274trlr (by decide +kernel) c1274trll_closed c1274trlr_closed
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24794848191) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793854809833) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 25410388447
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd03c803dc0f70fd3f300310000c0033303f1
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3fc83f330fccff
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 25410388487
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803d0ff40f23f300310000c0033303f1
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ff30fc0ff0fccff3c0ff0ff
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 25410388687
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83f100f4ffc0000c0033f0031
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 2868427
noncomputable def c1278tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ca00001081725800042084960001080002bdaf91c000000004000028000408000a043e470b258000420
noncomputable def c1278tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c96f6be4d1728010f93484a0043e4d2125810f93484a00001080b25810f9345c96043e4d0b28010f934
noncomputable def c1278tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591285384224) c1278tlll c1278tllr
noncomputable def c1278tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16487b60f24b9000883c942400220f21283daf9348496f6be4d0b283daf9345ca0f6be4d0059000883c
noncomputable def c1278tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21e5400021e72810000d79ca0650935ed83c942487b60f005935ed83c92e4d7b60f00000002281
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523597297724) c1278tlrl c1278tlrr
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590678976820) c1278tll c1278tlr
noncomputable def c1278trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x164d7b5eb64b921ed7ad942487b5eb650900087ad0000d7b5e5405900087ad92e40021eb405921ed7ad
noncomputable def c1278trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x164d7b57064b921ed5c1942487b570650900085c19424d7b5eb405900085c192e4002170405921ed5c1
noncomputable def c1278trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523618269101) c1278trll c1278trlr
noncomputable def c1278trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ca0043db29725810f6ca8496043db28002810f6ca9424d7b5704000010f3820000f6bce08b25810f6ca
noncomputable def c1278trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x84a0f6bdb28b283daf6ca5ca0f6bdb29725bdaf6ca84a0043db28002bdaf6ca2c96f6bdb2a125bdaf6ca
noncomputable def c1278trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1591286494922) c1278trrl c1278trrr
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523618268609) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35575701) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed7810f6bda87b40040000), (unpackWindows 11 3 5 0x1284a4b900b284a0b940b28424b5c96592c0028000), c1278t⟩
theorem c1278tlll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlll.values = true := by
  decide +kernel
theorem c1278tllr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tllr.values = true := by
  decide +kernel
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591285384224) c1278tlll c1278tllr (by decide +kernel) c1278tlll_closed c1278tllr_closed
theorem c1278tlrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrl.values = true := by
  decide +kernel
theorem c1278tlrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlrr.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523597297724) c1278tlrl c1278tlrr (by decide +kernel) c1278tlrl_closed c1278tlrr_closed
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590678976820) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trll.values = true := by
  decide +kernel
theorem c1278trlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trlr.values = true := by
  decide +kernel
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523618269101) c1278trll c1278trlr (by decide +kernel) c1278trll_closed c1278trlr_closed
theorem c1278trrl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrl.values = true := by
  decide +kernel
theorem c1278trrr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trrr.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1591286494922) c1278trrl c1278trrr (by decide +kernel) c1278trrl_closed c1278trrr_closed
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523618268609) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35575701) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 2868447
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233c83f2cff70fd0ff40f200f40310fc4ccc0000c003f3303d
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 79668467
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003b0003303cbc0f23003b003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 143668467
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003b0003303cbc0f23003b003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 207668467
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330f00c0000030000c033f00c
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f0f1fc3c430f1c00c400f1c03c730f1
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fcfc4003dc00f733f130fc7c3f10cfc4f3f1
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000cc00ef0038c0f2f00c800f2c03cbc0f2
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 271668467
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f10cfc703f1c00c403f130fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0003f03c8c00ef003800f2c03c8003d3cfc7f3f1c00f4c0f2
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 527668467
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000c00f230038c03200fc4003df00c8f0f1000c430f1fc03000000c000f00c0c333f0f1
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 719668467
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4f0ccfc33030cc000003000cc3300031
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003b0033303cbc0f23003b003d003cbf3f1ccfc4f3f1000f700f2
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 911668467
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc733f130fc403f1c0fc7c3f1000c4f0ccfc33030cc000003000cc3330031
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cf00333003bc00e0c0cf00f2303cb003dfcfc4003d003cbc0f2
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 1103668467
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10c3300031303c4f00c000003000cc033f00c
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033f00c800f230038003d3c3c7f0f100fc4c032
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1167668467
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4003100fc4f0cc0000030000c333f0cc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccc00ef0038c0f2fcfc4003d003cbc0f2
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 95668467
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc00c7f000300cc0f00330000030003000f00
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc030c0f00ecc380ce30f433d0cc43f100f40f2
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 159668467
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc0ff3030cccc33033cccc030f00c000003000cc003f00c
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff133fc7f0f100fc4c3f10c3c730f1000c4c031303c4f0f1
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1290tll c1290tlr
noncomputable def c1290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f203fcbc032003c830f203ff4cffd300f403fd30ff4c032
noncomputable def c1290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cfc0f30030cc0f330330f38cfcecffc8c00e303383003
noncomputable def c1290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1290trl c1290trr
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290trl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trl.values = true := by
  decide +kernel
theorem c1290trr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290trr.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1290trl c1290trr (by decide +kernel) c1290trl_closed c1290trr_closed
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 287668467
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc7c3f1c0fc4c3f10cfc70031fc3300031cc33000000c00030cc3c33003f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003cc00cf003f000f00033000c3003f003bc0f23003b00f2c00f400f2303c80003
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 415668467
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1333003103c4c0c0000c000033c0c
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f00e300f0320fc403d00c80f2
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 479668467
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f40f2c0380310000c0033303f1
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
