import SchneewolfMath.BusyBeaver.BB4Partition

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
