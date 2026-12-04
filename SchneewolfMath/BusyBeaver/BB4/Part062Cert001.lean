import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c189M : Machine 4 := unpackMachine4 14786629287
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00000c003c030c0
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc4fccc3303cccf30031
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb03230cb30d003700d0c34032
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc33f03ff0f3f3cb033cccc03f
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 14914629287
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cccf03000cccc03330c00c0303c0c3030000c0c03003c000000030000cc0030c0
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc4000d30cc40331c0cc43331000c433ccccf3303cc3333003cc30f330031
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c32330c83c32030c83032cc0cb0c32c00c8c30d000c8030d030370c0dc0c34c032
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffc0cfc0c3fc30fc00ff000fccc3330cccf0f20c3cb30f2300cf003f
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0x330ccc00), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 14978629287
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd00f30003100cc4300c0000030000030000cc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff033000ff30330c0c830f2300ccf033
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 15106629287
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373313cc400d00c70310f333cc3f30331
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf23fcbff230c8f32cc34032c0c8cf2
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc3cf3f300ff33f
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 15234629287
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0cc03f30c800d00c8cf200c40cc0f300c00000c003030331
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 15298629287
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c03030c00000c003c00cc0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d0c373313cc400d00c70310f333cc3f30331
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccff2ffcb0333cc8cf200cb03230cbcf2
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fcfccff300ff33f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 14274637287
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4033100f3033ccccf30300ccc03000c00000030003030000cc
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc0ff0000cc003000fc30320c3c80032cccc4000dc00c8f0f2
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 14594637287
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff00300fccf200c8c32000c3310f30031303000030000c0033000d
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 14210693287
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00c733cc000c4c3cc00f3303cc0cf3000cc0c033300cc030000000c00000c03030300cc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff003ff00ff3000f30f23c3c8003f0c0c8003dc00f43331c0cc4c331cccc430f2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 14274693287
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc000c400cc00f3033cc30300300c00000300000303300c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303fcf0f23000c003fc00c830320ccc73331000f430f2
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 14850693287
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30300ccc0303cc0c3300ccc0cf30330c03030030c00030000000c0033000c03000cc0
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x331c00c73031ccf30c3cc0cf30003100f3330cc33330c0cc0033300cc0c33303cc
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c830f2cc3c8303230cf7333d3c0c8033d300f7303d000f4c3310ccc73331c00f7033d
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccff033ff0cffc03ff033f003fcc0ffc00fcccf3000fcc033cf3c8fcf2303ccc03f
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 14914693287
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330300ccc03300c000000300000300c0c0
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c733cc000c4c3cc3033003ccc0f3033cc
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cb003d0c0cb3331c0cc4c3310ccc4003d
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03fc003fcc3c8f0f2300cf003f
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 14085901287
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7ccc00c703103330cc00030003000ccc
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffc32303bc0e00f703dc3c4cf1f3c4c32
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14089101287
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0ef03b03df3c403d30cb0f1c0c40f1c33000030000cc00c4cf1
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 14092301287
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403103c403d3300fc00000c003c000cc
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3038f0e00ff0f230cb3323ccb3f2
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 14121101287
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4031c0c7c31c330ccc0000c000333ccc
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3ef0f803fc0f4c3233c7cf100f7c32
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 14124301287
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1c330ccc0000c000333ccc
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3e00fcc32f3c403dc0f7c32
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14146709287
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c3000ccf00fc030300c033003000000c003c003c0
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d0cc73313cc4fcc00c43ccc330ccccf33031
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c3033fcbff2000f0f233c8f32ccf4c3203cbcf2
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3c3030f0c3cf0c33f
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14210709287
noncomputable def c207tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0033c0ccf003fc000f0303c0000003000cc000c3c0
noncomputable def c207tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3330cc0f3333ccc0033300cccc0303f0ccfc3030cc
noncomputable def c207tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c207tlll c207tllr
noncomputable def c207tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c43fcccff30003103f330fcc30f3033ccccf30cfcc
noncomputable def c207tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3dc00f4c03d03cf73f31c3cc4cf310fcc4003d
noncomputable def c207tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c207tlrl c207tlrr
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c207tll c207tlr
noncomputable def c207trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cb00f2303c830f2c3ff43032c03f70cfdc0ff400f2
noncomputable def c207trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff20cfcb33f23cfcb3cf2c33c8ccf20f3c8c3f2
noncomputable def c207trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c207trll c207trlr
noncomputable def c207trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc03f33cfc00ff30f0ccfc3cffc8fff23000c003f
noncomputable def c207trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff30ffc0fffc3ffc03ff033ff0cff333ff03ff
noncomputable def c207trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c207trrl c207trrr
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tlll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlll.values = true := by
  decide +kernel
theorem c207tllr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tllr.values = true := by
  decide +kernel
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c207tlll c207tllr (by decide +kernel) c207tlll_closed c207tllr_closed
theorem c207tlrl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlrl.values = true := by
  decide +kernel
theorem c207tlrr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlrr.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c207tlrl c207tlrr (by decide +kernel) c207tlrl_closed c207tlrr_closed
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trll.values = true := by
  decide +kernel
theorem c207trlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trlr.values = true := by
  decide +kernel
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c207trll c207trlr (by decide +kernel) c207trll_closed c207trlr_closed
theorem c207trrl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trrl.values = true := by
  decide +kernel
theorem c207trrr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trrr.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c207trrl c207trrr (by decide +kernel) c207trrl_closed c207trrr_closed
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14274709287
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x147401cd5111d51d00001a1c51d680007788207560001de3875a64000028200000000354140000000000800051d000002000000028d3080000008d335414
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51d68000a8d940000000085010000234c21405481d0077915951d50a8d381d207542a34e0745207401cd5110051d0028da4c00050a8d381d1481d0002968c
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 515795515036740) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x51d44000735e800000028d3520147402a34da9d51d00a8d36a7563800001c08000500000d0a7547401de45a400140000a37575a2000001c0800050a34cd0a
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1475a0000998f0005028d374dc052000a8dd4f7548002a3753d47540001dd3751d680000200e075600000e2b00050000074de07540001dd37
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570994427284858) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5622120026473) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x2a30028c28d3000280007000080000), (unpackWindows 11 3 6 0x1d52001481481d75474051d51d6a075681d514754000500000), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 515795515036740) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570994427284858) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5622120026473) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14338709287
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330ccc3030f0c03303c0cf00f000000c003300fc0
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4f3100f703dc0c4331cf30fcc00c7331
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0fff2000f00333cbcf23cc80f2c3c8ff2
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fc30c3c3cf0c33f
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 14466709287
noncomputable def c210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c210tll c210tlr
noncomputable def c210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcf23fcbff203cb0f2ccf4c323cc8cf2
noncomputable def c210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc30f3c300ff33f
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  decide +kernel
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14530709287
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4331ccc4f3100c70310f333cc3f30c31
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0f233cbcf23ccbf32ccf4c32f0c80f2
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcc0f0c3cf0c33f
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 14594709287
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcf23fcbff203cb0f2ccf4c323cc8cf2
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc30f3c300ff33f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 14658709287
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf73313cc403d00c70310f333cc3f30331
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03cc0cff2ffcb003c3c8cf230c8f3203cbcf2
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc30f3c300ff33f
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 14786709287
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf23fcbff203cb0f2ccf4c323cc8cf2
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc3cf3f300ff33f
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 14850709287
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f7ae05332680078140000002e0500000bef1000000000040010c80001006c32000040336a8000408
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f788a07326800028100000008a065ac800297ce6642fbf4d010c805fb3c00208fbf9921cc800897c
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3683215408436) c215tll c215tlr
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x866c000abff32d005fcbf0438047f2fc0080000caf9360000327f99900006a300202fbf2bc10c811f7da0000017df0b326805f7c2000a00016280080002fe59360000bf964d28000382000a2fbd62b599000068b
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309350264789) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8f805f17de00200010000), (unpackWindows 12 3 5 0x439996a1cccb5904330cdb9996b32936000433268000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3683215408436) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309350264789) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 14978709287
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x219b0008ed50020000bb94000000228100208ebf5921ac80089740001d788a04000000b8140001d7ae0500000baf1000000000040010c8000100cdaa000102010c805db3c
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43404772fe19b0002af7d6640001a8c0080000caf00202ebf2bda738000383934e0000e0c10c811d7da000a2ebd628000005d7c239ce0000e0f3268000383
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8e805d175e00200010000), (unpackWindows 11 3 5 0x86a1ac8219866dacc8008664d934ed39ce738000), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 15106709287
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf23fcbff203cb0f2ccf4c323cc8cf2
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc3cf3f300ff33f
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c217t⟩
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
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 15234709287
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73313cc403d00c70310f333cc3f30331
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcf23fcbff203cb0f2ccf4c323cc8cf2
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fc3cf3f300ff33f
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 15298709287
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330fc03030f0c33003c00000c003c033c0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf73313cc403d00c70310f333cc3f30331
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccff2ffcb033c3c8cf230c8f3203cbcf2
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0fc33fcfccff300ff33f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14594717287
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc403d03303cc00c4cc03030f000000c000300f0c
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fc0c3c30c03f33cb00330c83323ccb303
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 15234717287
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x44708501656740002521000000000850179e78024f7991959e0093de6459e78024f7991265600d3de7479e640000689000004472d214012642851587000008511c200000000000080004990000020000000000b4851679900001a34
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x28514b65678000d64fd265600285d4759e78000964fc00120000192f0004a144764bde79e0002593f799680000240d679900024f6a79e6400093da800058511cb0a0000028511c08000500000b0a65674000d3d49675400000d0b
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77309452645) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xa10a144000d000261447000080000), (unpackWindows 10 3 6 0x79e79679e65679959d79e656799012652656000480000), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77309452645) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 18114573287
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3331c0c4331ff333cc3f30031c333cc003330c000000c033003cc
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff00fcf2300c03f30cbf0dc0cb30dfcc430d3c34cf2
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 18114589287
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cb03230c8f0d0cc430dfc343ccff000cc0f000003303cc03f00031
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc03f00f3f233c83f23fc8c3f
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 18114613287
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032330c80f0d000c4030d300c833c00ff0030c0000000c000f30000cc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0f00c33030fc0cc3f233fc8c0f230cc8cf32333c83003
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 18114653287
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0c8c32300c0310000cc0033033d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 18114669287
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c433d3f33fcc00c70cc0f33cc00000cc003333cc
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00c03f30fccf2f3cb0323cf7f3d30c8c03
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 18447365287
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc403230c83cc00000c00330031
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc033038003c00fc03
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 18460165287
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fcc030038c0ef00cc320cc40320f3000003000cc00c4cf2
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 18463365287
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c83cc00000c00330031
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc030038c0e000fc03
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 18485765287
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff00fcc3f300c03e30fbc0330c80310cc40cc00000c00f30cf2
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 18492165287
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3e3fc8cf20fc803e30c80310cc40cc00003c00f300f2
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc03f00cffef3f83fefff8c3f
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 18495365287
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf8cf20cc8f3200f80310cc40cc00000c00f30c32
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00fcc3f0cfc0c3330cf03300fc03fc0fcc3
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 19010613287
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff330c80cd0f340cc000030000c4f32
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 19084165287
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc40320cc4031c0c7331cf330cc0f330c000000c00330fcc
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f30cfc3330fc0cec33800e33cbcf2c038cce
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 19093765287
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f33ccc333cccff30338c323cc80cc000030000c43ce
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 19100165287
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c803230c83320f3003100000c00330331
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380ce333bcce0c38f0e0038c0ef03bf0e
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcf33fcfff33ccff33ff38c33f0cccf3
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 19103365287
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc4c323cc83cc00003c00330031
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f3bfce30cfcce3fc80ce33383ce
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 19109765287
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c4c323f33fcc00c70cc0f33c0c0000c0c03333cc
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cc03f30ffcfec0cf0fef3c80fe33f8c33
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 19125765287
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ccccf3003ccc0f30c3cc30f0000cc0000003c0c0f0300cc
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31cfcc40f31c3cc4cf31cff300031c3f30cfcc0ff330031
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cf30fe3c3f83033003fb00fe0cfcb33f23cfc830fe
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffc30ffcc3fc03ff003ff00ff0c0ff303f3c0fcc0ff
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 63) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 63) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 19132165287
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f8ff233c83f203f80310cc40cc00003c00f30c32
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc333ffbffef0cfc3f
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 19135365287
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe33c83f23fc80310cc40cc00003c00f30c32
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f330cfc3300fc0ff
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 21772213287
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f10c340cc0000cc03f00031
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0e00ff3f2ccc8f32c3c8c0e
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21967365287
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f300cc00000c0c3030cc
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f31c0c4331ccc7f31
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8c3233cbff10fc73f13fc4032
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03ff003f038ccef33803f
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22287365287
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ec00c0f100000cc00c4c32
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 22351365287
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f100000cc00c4c32
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 22927365287
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff133c7cf10fc7fcc00c43cc00000cc3f300f1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03ff038cce33cbcf2303bcce
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21797789287
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x113e15e27844f00789e003615e2783d15e149c0f447852703515e149c003401e2780005e1494000215c8140001e14940f440002000000000800d440002000000072050d44785270
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x113c009e453d15e270f4034009e453d11e270f40017894353511e270f4d45789c3d00085b348400214850100000b3484f4615d8843d10076210d4615d8840000021404000789435
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 56975546500) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0xd7978574a3de1e15d2801578574a0051e15d2803400112e44f00044b8d7878574a35e0001c28f4616cf610050001c28f4402cf6144f8527914d4402cf6135185b3d84f7800070a
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x85e16d7d161785b5f0081e16d7c020000b1f4580002c7d160785b5f014857862805001e18a45c007862803578516e00d1e145b913c78516e44f5e145b917215e18a
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 66462439242) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 907320901) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x5e11e1857007000), (unpackWindows 5 2 6 0x3d135144f00d000), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 56975546500) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 66462439242) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 907320901) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 21797837287
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003300f1
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 21797893287
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c3230f80310003c0003300f1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 25026629287
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3032300cc00f30033000310000330000c030c00d
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 25026709287
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0033030cc3c330f00c0000330000c033f00c
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cbc03d0c0c800310cf30f3ccfcf30c03d
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf0f3fc3cc00f3fc3c8c033f00cc30f3
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fc00ff303fcc03f3cfcff3f3000ffc03f
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 25455365287
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fc0f333f8ffe0fc4000033003130c83f3
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 3973765387
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc03330cc33333c000030000f0300c
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ccc4f3103c4c313f30031c0c4331
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2cfc4c32f0c8cf2
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c3033338fce300f303
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 7813765387
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c033c00c0c033300cc0000000c00003000c300
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331000c430310f0c433cc0033030cc0f3303fcc
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23f0c8f3323fcc8f032003c40cf10c0c83c32
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0fc38030300c3c3c0e3cfc8fff20c038330e
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 9093765387
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333330c03330ccc3033c00003000cc0300c
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ccc4f3103c7031cf30fcc00c4c31
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f32cfc4c32f0cbf32
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0cf030c3cc033c38cce3f38303
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 10373765387
noncomputable def c256tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30030cc0c33300c3c033f00cf0000300cc0000000c00030c00c0c0
noncomputable def c256tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3333cccf33003cc30f3330cc33330c0cc33c3000cc0c3303ccc
noncomputable def c256tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c256tlll c256tllr
noncomputable def c256tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc433310f0c73c3100cc43031cc0c400310ff333fcc300c4cc31
noncomputable def c256tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff133fc4ccf100fc4c3f1003c4c0f133cc43f31cfcc40cf1
noncomputable def c256tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c256tlrl c256tlrr
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c256tll c256tlr
noncomputable def c256trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f23cccb3f323fccb3c323f0c80c32cc0c8f0320f0cb3332
noncomputable def c256trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf038330e0c03b300e0f038f3f2cffc8fcf20f3cb3cf2ccfc8fff2
noncomputable def c256trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c256trll c256trlr
noncomputable def c256trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f3003ccf383fcecff383ccecf33830ce0fc3b3f0ecc33833ce
noncomputable def c256trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f33c3f3f0300c3cc30fccc0c0f03cf00c03030cc0c3f03
noncomputable def c256trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c256trrl c256trrr
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c256t⟩
theorem c256tlll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlll.values = true := by
  decide +kernel
theorem c256tllr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tllr.values = true := by
  decide +kernel
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c256tlll c256tllr (by decide +kernel) c256tlll_closed c256tllr_closed
theorem c256tlrl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlrl.values = true := by
  decide +kernel
theorem c256tlrr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlrr.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c256tlrl c256tlrr (by decide +kernel) c256tlrl_closed c256tlrr_closed
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trll.values = true := by
  decide +kernel
theorem c256trlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trlr.values = true := by
  decide +kernel
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c256trll c256trlr (by decide +kernel) c256trll_closed c256trlr_closed
theorem c256trrl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trrl.values = true := by
  decide +kernel
theorem c256trrr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trrr.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c256trrl c256trrr (by decide +kernel) c256trrl_closed c256trrr_closed
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 21893765387
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33310fcc400310cf303fcc0c0c4cfc000330c0c000000c00030f0030cc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cc383f0e00c0cf3f23ffc8f032033c430323c3c8300e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 23173765387
noncomputable def c258tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c30cfc030030c30c3330003c000000c00030300c3c0
noncomputable def c258tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3033ccccf300fcc3333003cc3033030cccc330c3cc
noncomputable def c258tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c258tlll c258tllr
noncomputable def c258tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc43331cccc40f310c0c73031cff300031300c4c331
noncomputable def c258tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff100fc4c3f103fc40cf1cfcc400f1303c4ccf1
noncomputable def c258tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c258tlrl c258tlrr
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c258tll c258tlr
noncomputable def c258trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcb3cf23f3c833f23c3c80cf2cc0c8f032cc3c83cf2
noncomputable def c258trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33b330e0fc3b3f0e0c03b300e0ffcb3ff23ffc8330e
noncomputable def c258trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c258trll c258trlr
noncomputable def c258trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00c3003cc00c3c03ccf383fce0f33b3cce0cf3b3fce
noncomputable def c258trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3f030cc0f330303c0f3f03
noncomputable def c258trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c258trrl c258trrr
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c258t⟩
theorem c258tlll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlll.values = true := by
  decide +kernel
theorem c258tllr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tllr.values = true := by
  decide +kernel
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c258tlll c258tllr (by decide +kernel) c258tlll_closed c258tllr_closed
theorem c258tlrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrl.values = true := by
  decide +kernel
theorem c258tlrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlrr.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c258tlrl c258tlrr (by decide +kernel) c258tlrl_closed c258tlrr_closed
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trll.values = true := by
  decide +kernel
theorem c258trlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trlr.values = true := by
  decide +kernel
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c258trll c258trlr (by decide +kernel) c258trll_closed c258trlr_closed
theorem c258trrl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrl.values = true := by
  decide +kernel
theorem c258trrr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trrr.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c258trrl c258trrr (by decide +kernel) c258trrl_closed c258trrr_closed
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 136965387
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf0330c8c0e0c0f03103c70cc00000cc00c70f1
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 140181387
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f03230c8c0e00c40f10000cc0033030d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 140197387
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303030cc0ec0c8c32000c0f100340cc0000cc000c430d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 140213387
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0d300c80cf1000c400f100c3433c00ff0030c0000000c000f30000cc
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0e00c0c3c0e33fc8300e0cc38c0f2333c8c332330c83c3233cc8c3f2
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 140221387
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340f0d030c400f1033c400cc0333033c00000030c00ff000031
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e00c0ccff20c038330e303c8ccf20c0c833320fcc8c3f2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 140253387
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f03230c8c0e00c40f10000cc0033033d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 140261387
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0ef03b0323cf7f3d30cbcf103c4cf103300003303cc000c433d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 140277387
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc0c40f1c3c70cc0000cc00330031
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30c0f3033c0cc0eccf703230c8c03
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 140301387
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d000c400f1033c43fc00000030c00cf0000cc
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030c038330e0fc38c3f2300c83032303c8cff2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 140317387
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030330cc0320c0c8300e000c400f10000030c000330033d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 143365387
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f00330c8c0e0c0f03103c70cc00000cc00c70f1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 152997387
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c8c0e000c0f100000cc00c400d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
