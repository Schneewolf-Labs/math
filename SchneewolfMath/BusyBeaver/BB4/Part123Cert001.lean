import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def c191M : Machine 4 := unpackMachine4 443433257
noncomputable def c191tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2200030d31aa8ed27a856aafb49ea31aabed27a80000fb206015aa800050c000000006014438000180c10e00006015aa8ed27a8
noncomputable def c191tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1640c8075550000201047000008040000003201c6aafb494f00088ed27e056aa3b494f31aa8ed253c56aafb494f0008bed27e0
noncomputable def c191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2347535412) c191tll c191tlr
noncomputable def c191trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x80001a3a38d5a4fb55aa880000e0a3820000382d55401db52755549f6d498e08000ec7411c49f6d210001693ed16aad5a4fb55
noncomputable def c191trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47127da5af5550076913047001da44f55549f696baab5693eb6a38d5a4fada00000036248000590d892aab4000eb6800049f6403
noncomputable def c191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602703502) c191trl c191trr
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2929704581917) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93ec01d9f690ed2b49efb200018000), (unpackWindows 10 3 5 0x238d555a04718d555aa8011d5551c12aa20000), c191t⟩
theorem c191tll_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tll.values = true := by
  decide +kernel
theorem c191tlr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tlr.values = true := by
  decide +kernel
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2347535412) c191tll c191tlr (by decide +kernel) c191tll_closed c191tlr_closed
theorem c191trl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trl.values = true := by
  decide +kernel
theorem c191trr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191trr.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602703502) c191trl c191trr (by decide +kernel) c191trl_closed c191trr_closed
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2929704581917) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 507433257
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd003700dcc370c1300730103073c1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2c0c83320f373cd00cb332
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c0030cf80fe0ffb003
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 827433257
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370c13307cc1f03300100c0c3030300c1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3c803e03cb0f233cb03e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 891433257
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03070c10337c0c00c0c303033001
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccfcf203cb0f233c803e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1083433257
noncomputable def c195tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc03cf0cf3c30cf0cc3c00cf0333c0c0f0003c300f00ccc000300c0c03c300fcc030f0
noncomputable def c195tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3330f0cc0333030ccc0330c0cccc3333f0cccc303f0ccf030300ccc0303c0c0cc3000cc
noncomputable def c195tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c195tlll c195tllr
noncomputable def c195tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf04c0c13330400c130c04cf01c0304c0010ff333fcc0cf303ccccf330fcccccf30cc01
noncomputable def c195tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c37030d30c37cc0dc3034cc0d00c37c00dc0034c00d33f04c3c10cf0733c1000340c0d
noncomputable def c195tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c195tlrl c195tlrr
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c195tll c195tlr
noncomputable def c195trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00cb0fcd33f34c3cd00f3703cd03f370ccd303340ccd003370f0d33c37cf0dc0334cccd
noncomputable def c195trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00f8cff2000fb33f230fc833f2c3fc803f2c33c8ccf2c03cb0332c3cc800f2303cb03f2
noncomputable def c195trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c195trll c195trlr
noncomputable def c195trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ccc0330c0cc0033c0ffb0ffec00cf0cfe303f80cfe003fb0c3ec0cfb0f3ec03f8ccfe
noncomputable def c195trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfccccf330fccc0f330cccf3333c3ccf03333f0cc03330f0cc0c33c30cccc33cf0ccc333
noncomputable def c195trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c195trrl c195trrr
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c195t⟩
theorem c195tlll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlll.values = true := by
  decide +kernel
theorem c195tllr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tllr.values = true := by
  decide +kernel
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c195tlll c195tllr (by decide +kernel) c195tlll_closed c195tllr_closed
theorem c195tlrl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlrl.values = true := by
  decide +kernel
theorem c195tlrr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlrr.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c195tlrl c195tlrr (by decide +kernel) c195tlrl_closed c195tlrr_closed
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trll.values = true := by
  decide +kernel
theorem c195trlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trlr.values = true := by
  decide +kernel
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c195trll c195trlr (by decide +kernel) c195trll_closed c195trlr_closed
theorem c195trrl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trrl.values = true := by
  decide +kernel
theorem c195trrr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trrr.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c195trrl c195trrr (by decide +kernel) c195trrl_closed c195trrr_closed
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1147433257
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c0304f30cfcc30c001cc030330c000c030300c033330c
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc03373cc13f307fcc133307ccc1f03040cc1c33043cc1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf23f3c8ccf2f33c83cf2f03c80cf2003cb00f2303cb0cf2
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ccc0333c0cccc333c0cf8c33e000fb003e00cfbc33e
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1211433257
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3403203370cd0f373c1c0340c1c007301c30730d
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0feffc803e0cf83f2cfc8cf203cb0f2f3c8ff2
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf3333ffbffef3f83fecff8c33
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 10299473257
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c307c0c00c0c303033001
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec0f8cf200c80f2c3cbcf2
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 123513257
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f4001c0040c130300cc00c0c3000330cc
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3c3c803ec3f403203c80c3
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 187513257
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3c803203c803e03f40c1c304c0c00c0c30c0070fd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 251513257
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f200c80f203f70c1c0f70fdc004cccf330c0c00c0c30f0300c1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf0cfc3f30f0fe330c3c3c0fbff200fb3f2f3c83f23fc80fe
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 443513257
noncomputable def c202tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x313e4170c4c04f805c313313e0170c4c04f905c31300098000e340000000060384380001800000fda0600009bf68e34
noncomputable def c202tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26fdc1fc3989bf70e5ce6263dd39727c9ee0fe5cc4f945c31339898000e5c9f26000f9727c9ee8fe5c
noncomputable def c202tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85447871564) c202tlll c202tllr
noncomputable def c202tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9f08000f6740006d03201e4f8000163713e000020100263dd1fc39898f747f004f800008040000003201
noncomputable def c202tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc4f947efd067cc6e8bf41c4f907efd067cc000bf4104f947efc8793e3f705bde4f83dd16f67cc6e0bf41
noncomputable def c202tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85431664417) c202tlrl c202tlrr
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3953986570224) c202tll c202tlr
noncomputable def c202trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x36648002000068e0008fda1a3b13e007bf519f31b83f7340006e8fdcd9f31ba3f7367c20000382
noncomputable def c202trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4f801de7ea7cf6e8fbee9f30005e7ea7cf0003beee63c0002ebb98f3f70baee63c3dd2eba7cf6e0fbee
noncomputable def c202trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114350482) c202trll c202trlr
noncomputable def c202trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x147ed00e7cc6e979fa000107ed00f13e51f79fa04f907de7eb13e41f79fa04f947de7ea7cc6e179fa
noncomputable def c202trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9f27ba2e1ce7c9800b8739f27b82e1cc13e51fb863c4f801ee84c13e41fb863c4f907ee18f13e51fb863
noncomputable def c202trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85362981395) c202trrl c202trrr
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3383897848314) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115408333) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x51fb83f601ec7ba3f70dd1fb83f745ee0b0016fda00018000), (unpackWindows 8 3 5 0xc4f809f27cc4f93e626004e7c20000), c202t⟩
theorem c202tlll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlll.values = true := by
  decide +kernel
theorem c202tllr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tllr.values = true := by
  decide +kernel
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85447871564) c202tlll c202tllr (by decide +kernel) c202tlll_closed c202tllr_closed
theorem c202tlrl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlrl.values = true := by
  decide +kernel
theorem c202tlrr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlrr.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85431664417) c202tlrl c202tlrr (by decide +kernel) c202tlrl_closed c202tlrr_closed
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3953986570224) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trll.values = true := by
  decide +kernel
theorem c202trlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trlr.values = true := by
  decide +kernel
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114350482) c202trll c202trlr (by decide +kernel) c202trll_closed c202trlr_closed
theorem c202trrl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trrl.values = true := by
  decide +kernel
theorem c202trrr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trrr.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85362981395) c202trrl c202trrr (by decide +kernel) c202trrl_closed c202trrr_closed
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3383897848314) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115408333) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 507513257
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333dcf0703d0cf40c10c073013c070c1
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032c3f43fdcff4332
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c30cf80fe0ffb0c3
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 763513257
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff300f8cf300c80f2c3cbcf3
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 891513257
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004fccff30ccc00c0c303033ccc
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c803203cb0fdc30703d03f73fd
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f803ecfc8ff2ffcbc3e
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf33ffbffe33cc3f3
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1083513257
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff30cfcc0ff300fccccf30f3ccc3f30300c0ffc33ff0c3fc000300c0c00ff033fc033cc
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fd00ff703fd303f400fdc03f7c0fd0ff070fc133f0700c13000400c103f073fc1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303fe000f803fe0ffcb0ff233fcb3ff2c03cb0032003c8cffd03ff70ffdf3ff40ff2
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff30ffcf3ff3c3fccf3f303fcccff30cfcf03f330fcccffe03ffb0ffe00fcf33f3
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1211513257
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb3fd00c80fdc30703dc3f70013f33fcc333003030c0c0cf3300c1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3cfffe33cc3f3cff803e0ff8ff20fcb3f2ffc8ffe
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 123433277
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337fc103373c1c3043c13f07cccf030cccc3c003030c00f030300c1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0f0fec0f80fe0c0fff2cfc8ff2f3c80f2c3c8cf20fc803e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 187433277
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0300f80f2c3c8303c3370c10334c0c00c0c300307032
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 251433277
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0300f80f2c3c8303c3370c10334c0c00c0c300307032
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 443433277
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0cfcc030f0cc3c33c30000c33030030c33330
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040c0c0f0333ff00cfc333f00ffc0300c
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8c032330c80fcd3333403cd30f34cfcd
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c330303c0c003e03cc8cf32003c80c3e
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 507433277
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1030343c0c000040c010ffc33ff0cf3c033f0ccfc0300c
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32330c8cfcd000c8c03200f34c3cd303340ccd333340fcd
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c000300c0c3303003c8003e30cc80f3233cc80c3e
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 571433277
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03000c1ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c3f03003c8003e030f8cc3230cc8cfcd33334c3cd300c8cf32
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 827433277
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdf0300c100c0c3030330c1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33f3c803e03cb0f233cb03e
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 891433277
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040cdc337c0c00c0c3030300c1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccc03ec3c8cf2f3c8333
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1083433277
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340ccc3333000c1cc030330c000c330300c033330c
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333300cfb033e0ccccccf2003c8c0f2033c8003e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1147433277
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304c0cdcc030330c000c330300c033330c
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccc033e00ccc3333033c8ccf2300c800f2303c8003e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1211433277
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3cdc0cb33203370cdff300c1c3043cd
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e03f803ec0f833ecfc8ff233cbcf20fcbff2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cff8ffe33fbcfe0ffbffe
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 123513277
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0f2c0c80f200f80fd03070c1033003030c0c0cc3330fd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 187513277
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc300f80f2c3c83c3c3f70c103f4c0c00c0c300307032
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 251513277
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fdc3040fdc0c8cccf330c0c00c0c30f0300c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c303fb0fecf0fff200fb3f2f3c83f23fcb03e
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 443513277
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd0030700c10c3303f0ccfc3330cc33c300f0cc3c30300c000c330303c033cf0c
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0cf3c3300f8c3f2000f833c300fc830f2cc3c800f2300cbc032c03cb03f2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 571513277
noncomputable def c223tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc3c330ff0cffc3030cc3c033f00c000c330300c0303f0c
noncomputable def c223tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff30f3ccfcf303fccff33033cc0f3333ccc3f33333cc
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c223tlll c223tllr
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3c800f20c3cb30f2f03f4c032fff3000c1303f7c032
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc3f20cfcb33f2ff3c803f20f3cb3cf23f3c8c3f2
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c223tll c223tlr
noncomputable def c223trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03e03cfbfff2000f8c03e0ffcb3ff203fc8cff2f3fc8fff2
noncomputable def c223trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fbc0fe033f8ccfe3fcfbff3ef3cf83f3ecfcf8c0fe
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c223trll c223trlr
noncomputable def c223trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff833feccff8f3fe00ff8c3fecf3f8fcfeff3fbc3fe
noncomputable def c223trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3cfff8fffe33ffbcffe0fffbfffe
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c223t⟩
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  decide +kernel
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  decide +kernel
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 763513277
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf030ccc00c0c303033ccc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f3c803e03cb0f233cb03e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 891513277
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c00c0c303030ccc
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cb032c3040fdc3f40f2
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c225tll c225tlr
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfffecff8ffe0fcfcfec3f8cfe00fb3f23fcbff2c0f83fe
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1083513277
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ccfc33033cc3cf33f00c000c330300c030f0cc
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2f03f4c032f00c800c10ff30ffccfff30c0fd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e0ffc8fff2fffcbf3f2fc3c833f23cfc80ff2
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccc3fe303fbc0fe00ffbc3fe
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1211513277
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb0fdc3040fdc0cbfccf330fccf03003030c0c0c33300c1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3c3f803ec0f8ff20fcb3f2ffc83fe
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 187409297
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc30f30cfc030300c3c030330c30cc00330c0cc3c030000c0c0300c0c3c330
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304fcc1f33070cc1333043cc1fc30730c13c30700c1c000400c10c3040cc1
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cbccf2033c8f0f2fc3cb0cf20c3c800f2c03cb00cdc003400cd000cb30f2
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c33000cc33ef0cfbc00300cf8c03ef00fbfcf2cf3c8fcf2000fb033e
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 187417297
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f200f803203370cd03c80c1cc04f01000403030c0c0c0c070c1
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 187425297
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45e39ce76348880039d88eba01ce7600778e739d83eba39ce6a0faece739a80000000060104380001803eba01ce6a00088000d34
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfaa007354d000f39cecf4008ce73b3d8e9001ced140000003201045f39ce760003ce76d648e9000008074820003b1d
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32160299480) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23a4007689200013b64e08002000068e0000003624807d4e73b753ea939cd53407d0e73b75047439cedd74820000382
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d4e73a5b002339d9fa811d000040301f439ce96c07d4e6aed2047439dba880004e76cc601f439abb48003ce767ea
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82275486) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1076441331021) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x273b4e731ce601cc0018000), (unpackWindows 7 3 5 0x8e807d00118e90001f4820000), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32160299480) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82275486) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1076441331021) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 187433297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c03e03cb0f2c00f0cdc3040cd000403030c0c0c0304032
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 187513297
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c03e03cb0f2c00f0fdc3040fd000403030c0c0c0304032
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 251409297
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c3cc30300ccc030330cc0cc0c330000c0303000cc3c330
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc1003343cc1cf304fcc1c3304ccc10030700c103307ccc1
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2cf3cb0cf2333cbccf2303cbc0f2c00c800f2c03c80cf2
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030fc33e3000cc0c300cfb033eff3c8003ec00f8c33e
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 251417297
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3c803e00c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 251433297
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30300f80f2c3cb003c3370c10334c0c00c0c300304032
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 443409297
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c30cf80f200fb0030304c0c3c3033000c0c303cc00cd
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 443417297
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303340f200f830100c0c3030300c1
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 443425297
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb0030f3433203c8c0c0304cf000c0c303fc00cd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 443433297
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00c03e0cf83030334f0c0304f3000c0c3030300f2
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 443513297
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f00300f833ecc0c0fd3c300c13cc003030c033030300f2
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 507409297
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0400c1cc007330c0c0043301cc03333300c0300330000c330300ccc0330c
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c33330c033e333c8003e3000c00f2303c8cccd303340ccd300c80cf2
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 507417297
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f0f200fb03203370cd03c80c1cc04f01300403030c0c0c0c070c1
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 507433297
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0cf3c030f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303400cd030043c01003043c0c000073ff0ccfc03ff00c0303001
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33203cc8cc32300c80c3200cc80fcd33f3403cd03334cccd30f340032
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0c3f0330c0c330303c0cc0033300c0c3e003c8003e0000c0303
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 571409297
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1333430cffc0c0c3c30cf0f3c033000c3c30fcc0ff0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3c00f303c30c0f200f83323f34c323cc833e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 571425297
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3030f0c0307cf000c3c30fcc3ff0
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30c03e30c8f3203c833e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8315361297
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0f200c0c0c030403e
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 22395361297
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c0f200c0c0c030403e
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 763409297
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc033e300ccc0f3003c80cf2303340ccd33334003e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 763417297
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03303c80cdc3370f203073013c04c0c00c0c300c070c1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 827409297
noncomputable def c250tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330000303330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c250tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c30cc0cf3030030c3c0300c0c30033c00c0c0330c0c
noncomputable def c250tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196620) c250tlll c250tllr
noncomputable def c250tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30730010030700c13cc33f30cf0c30330cccc303001
noncomputable def c250tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc37fcc10c037300d0f3073cc1c3304ccc1f3304fcc1
noncomputable def c250tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c250tlrl c250tlrr
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c250tll c250tlr
noncomputable def c250trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3343ccdcf334fccdc3334cccd30337c0cd03337cccd
noncomputable def c250trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c8ccf2f33c83cf2cc3c80cf2003cb00f20c3cb0cf2
noncomputable def c250trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c250trll c250trlr
noncomputable def c250trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cfc33e000cf003300cfb033eff3c8003e300f8c33e
noncomputable def c250trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc0cf3c33ccccf3c03ccc0f300ccf0333003cfc0f3
noncomputable def c250trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c250trrl c250trrr
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c250t⟩
theorem c250tlll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlll.values = true := by
  decide +kernel
theorem c250tllr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tllr.values = true := by
  decide +kernel
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196620) c250tlll c250tllr (by decide +kernel) c250tlll_closed c250tllr_closed
theorem c250tlrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrl.values = true := by
  decide +kernel
theorem c250tlrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlrr.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c250tlrl c250tlrr (by decide +kernel) c250tlrl_closed c250tlrr_closed
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trll.values = true := by
  decide +kernel
theorem c250trlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trlr.values = true := by
  decide +kernel
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c250trll c250trlr (by decide +kernel) c250trll_closed c250trlr_closed
theorem c250trrl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrl.values = true := by
  decide +kernel
theorem c250trrr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trrr.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c250trrl c250trrr (by decide +kernel) c250trrl_closed c250trrr_closed
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 827417297
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0f200fb03203370cd03c80c1cc04f01300403030c0c0c0c070c1
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part123
