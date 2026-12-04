import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1194M : Machine 4 := unpackMachine4 4225893487
noncomputable def c1194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1194tll c1194tlr
noncomputable def c1194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff00ff03c3c8cf2f3cbcc3
noncomputable def c1194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1194trl c1194trr
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1194t⟩
theorem c1194tll_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tll.values = true := by
  decide +kernel
theorem c1194tlr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tlr.values = true := by
  decide +kernel
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1194tll c1194tlr (by decide +kernel) c1194tll_closed c1194tlr_closed
theorem c1194trl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194trl.values = true := by
  decide +kernel
theorem c1194trr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194trr.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1194trl c1194trr (by decide +kernel) c1194trl_closed c1194trr_closed
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 4289893487
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff00ff03c3c8cf2f3cbcc3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 4417893487
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff00ff03c3c8cf2f3cbcc3
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 4545893487
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff0cff33c3c8cf2f3cbcf3
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 4609893487
noncomputable def c1198tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30330c03c303f0000000330003c00030c0
noncomputable def c1198tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0f03ccccf3fcc00f3033cc03f303303c
noncomputable def c1198tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c1198tlll c1198tllr
noncomputable def c1198tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f3f0fc033f330fc303f3c0fc0c3f0f0fc
noncomputable def c1198tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f7f03100cc7fcfc0f3f33cfc3f3f00031
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c1198tlrl c1198tlrr
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1198tll c1198tlr
noncomputable def c1198trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf4c33df0cf7f03d0c0f7303d3c0f4033d
noncomputable def c1198trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cbf032303cbc0323ccf7f33d300c83032
noncomputable def c1198trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209725) c1198trll c1198trlr
noncomputable def c1198trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3ccf0f3fc3ccf033333cbccf20f3cbf033
noncomputable def c1198trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3ff00f0c03f300f3c03c330f
noncomputable def c1198trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c1198trrl c1198trrr
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1198t⟩
theorem c1198tlll_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlll.values = true := by
  decide +kernel
theorem c1198tllr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tllr.values = true := by
  decide +kernel
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c1198tlll c1198tllr (by decide +kernel) c1198tlll_closed c1198tllr_closed
theorem c1198tlrl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlrl.values = true := by
  decide +kernel
theorem c1198tlrr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlrr.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c1198tlrl c1198tlrr (by decide +kernel) c1198tlrl_closed c1198tlrr_closed
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trll_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trll.values = true := by
  decide +kernel
theorem c1198trlr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trlr.values = true := by
  decide +kernel
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209725) c1198trll c1198trlr (by decide +kernel) c1198trll_closed c1198trlr_closed
theorem c1198trrl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trrl.values = true := by
  decide +kernel
theorem c1198trrr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trrr.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c1198trrl c1198trrr (by decide +kernel) c1198trrl_closed c1198trrr_closed
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 4737893487
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ff0cff33c3c8cf2f3cbcf3
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 5249893487
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3d30cb003c3f00310003c0003f3031
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 5633893487
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc32c00c0310003c0003f0c3d
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 5889893487
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033303cc3230f7c3df0cb031f3f0031c3f0000f0000fc33f0c31
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 5953893487
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3d30cb033c3f00310003c0003f3031
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 7809893487
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0fc0c4c3d30c80fcc3f003c0003c00c0f0031
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 8449893487
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f0c3c0003c0000f3c3c
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3230f7c3d30c8c33
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 8513893487
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c0000f3c3c
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3230f7c3d30c8c33
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 9089893487
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156014a2d39b580528b45c78015de90002b70daac8f36dc36ab00004a4d10000018935e500558000100000000004038938000100000029344000000057794
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23c48002b9d000a000aeb4000000228100012688a0571e0000489dae229371c0ab8ca4dc70e6d7894a2d171e624d7ec2ae229371c36b8ca4dc70
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23054330036) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa2935628002ca4d58a8f36dc49b563c48000382000a000162b9b5c9b86c55c7926e372571e62526bd5c780149af400062526bd015726e1b14002b7126d5
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7800295f8f1e000a57f6b88002e4b2ae2dc4b92f6b8b712e4b016b26e24df9bac9b89378f372935788007b7129378f1edc4a4dcab88002e4b
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2460355974626) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 337597) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9370dc4b1290052949a29340010000), (unpackWindows 9 3 5 0x2e3c8f37b5c4ab8f36b01571e240028000), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23054330036) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2460355974626) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 337597) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 9153893487
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480507ac0001682da500000055694000b5b2e6900000a0b1000000000040005480001007e920000400000420b100
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bf4000aa940004162281000a000aa94a97d4d5b687eb20154d61facd4d53582a5e0156da00000002281
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22777235372) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28a0b48a4bf46a9ab94002800048a4bf40001228002d6d05cd000168416d40548ab65bd01526ad96f52fd0aa6ae5
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a000a15ca978002d432a5f5b4350c0598ab682f4bf42adb3092fd1ab6cc2001b5b420bc0599ab682f
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740340874) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 329141) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1ab6156d535402ad6d0b42001421058a0b354c2a980010000), (unpackWindows 5 3 5 0x25fa2a5e02a40028000), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22777235372) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740340874) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 329141) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 9729893487
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3133f3cfc00c7c3c0003c0003000fc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbc33303cc3200f4c3df0f7c32
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 9793893487
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33133f3cfc00c7c3c0003c0003000fc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc3230f7c3d30c8cf2
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 10245093487
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3200380310003c0003f0c3d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 10248293487
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3200380310003c0003f0c3d
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 10261093487
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3200380310003c0003f0c3d
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 10264293487
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3200380310003c0003f0c3d
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 10280293487
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4cfc0003c0003f3cfc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3e303c03ef0f4c32f0c8c3e
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 10283493487
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3200f80310003c0003f0c3d
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 10296293487
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f000fc3c3f0f30000000f0003f00003c0
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f43c3d003f40cf1000c40f31003c4303d
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f8f03e0f0f8003e0c0c83c320cfc8303e
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ff30f0c33c3c0f0ccf8300ffc03ffc0f
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 11649893487
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c8003003c0310003c0003f0c3d
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 11713893487
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x68dd7988100000575e3db2c14b5c009d78c052d774875e3000000009d4c5000000a075e180000000000800014b000002005cc2c00000800000062075e18
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x52c875e3d74000500009d2d2d730000274b4014b09d78f5d5cc8dd21d21e00000000085010052c00a05dd0014b798817745cc8c009d21e0000081d78501
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1799591338080) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14281d2de80006798423522d730275e8d88b5cc21d7a3620001400002c28b5cc00000b0a2d73087487634000600281d8d00019e6207634000600262342
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14b5dd798320c000575e6106f0004c000261dc52d700008c830056c275e60fc015b21d7983f000002610180c00006105060300001e610505c00000026104f
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23119481722) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 199887942720909) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1e62000280875e09d79881d0a075d21d00275d79800261e61021d202748000080000), (unpackWindows 6 3 6 0x14b5cb5cc0052c0006000140000), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1799591338080) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23119481722) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 199887942720909) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 12289893487
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ff0cbc3d30c803330c7cfc00c40fc0003c0033f0c3d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 12353893487
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c8033003c0310003c0003f0c3d
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 14081893487
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f4c3203f0000f000031
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15361893487
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3230f7c3df0cbcfc00c40fc0003c0033f3c31
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 16641893487
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0f4c32f0cbcfc00c40fc0003c0033f0c3d
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 18049893487
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30c8c3df0f7c0300c4cfcf3f00fc0003c00c3f3031
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 18689893487
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cbc3d30cbc33f0c7cfc00c40fc0003c0033f0c3d
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 18753893487
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f0f4c32f0cfcfc00c40fc0003c0033f0c3d
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 20481893487
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f4c3203f0000f000031
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 21761893487
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff0f0fc0cff00fc000000f00000f0000fc
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff400fd3c3f40f310fff0fffc000c4303d
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1229tll c1229tlr
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffff03f0ffc8303f0c0c80ffd0fff4fffd0cfc8f0ff
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 23061093487
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cc8f3d30c80ce00c7cc003f03000003c00fc00c3d
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 23080293487
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 23083493487
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe30fc0fef0c8c3ef0f8cfe
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 23086693487
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 23093093487
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff0f0fc0cff00fc000000f00000f0000fc
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc830320cfc80f310fff0fffc000c4303d
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1234tll c1234tlr
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffcf3fffc3fc33fffcffff03f3fff8303f03ff8f0fe0cff8f3fe0fff8f0ff
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 23096293487
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3fc03ff000fc00000f00003f00f0fc
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff433fd03ff4303d03cc403f103fc403fd
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff833fe3cff830fe0cfc83ff2003f8f0fe
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ff0fffff0ff3fff8303ffc0fc33ff
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 23099493487
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803130f4cfc0003c0003f0ffc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe03f8cfe0ff8c3f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 24449893487
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303200ff40ffd0c0f4003103cc400fd3cff000fc3c3f003c000000f00003f00fffc
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fff03f003fc0fc30ffc803c30c0fff0ff
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 25089893487
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fcc320fcc0ff33f403130f40fc0003c000ff0ffd
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 25473893487
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c4c3d30c8cfc0003c0003f0ffc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 1294693547
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc40031300c7c031003f0c0fc0000300003c003c0fc
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003c30ce3c33bf0cecc0f430323cfc7f3f10c0f73032
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 2574693547
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc7c3f1c00c403f1c0fc4c0fcf03f000fc00000f000c03f00031
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fcc338f0cefc33b303d0c0cbf3f1ccfc4f3f10c0f430ce
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 7694693547
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc7ffc00c7cfcfcf00fc0ff3fc00303cc03c000003003c00fc03c3c
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf3f38ff2333b00f3cc8ffd30c8f3d00f4c3d33f4cf2
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 8974693547
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c000f000fc
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f31fcc7c31fff003130c4331
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffd30c83fdf0f4cfdf3f4ffd
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cccef3c8ff2ffc8fce
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 10254693547
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f4c3233380310003c0003f03f1
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 14094693547
noncomputable def c1245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf0c3cf0f0fc00f033c0ff00cc003030c03c000003003c00fc03cc0
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f13cc7f310cc4031c0c73313ff03fccff0cfc03f30fcf3f3ffc
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1245tll c1245tlr
noncomputable def c1245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f733df0f433dc0f4ff1ffc403d30f4f3d
noncomputable def c1245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ffff3bcce3f3b03fffcbcf23fc8f32fff4c3233c8cce
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tll.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tlr.values = true := by
  decide +kernel
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trl.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245trr.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 15374693547
noncomputable def c1246tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14e7678154c9000000027d3140000205df4c5000009e0542000000000000801d247000002000052c0000080000009e055314
noncomputable def c1246tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7498df4e780e000057d39e0380058df4e780e001635539e03814e74009f4c92339d0027d3240001554e780e1d2635539e038
noncomputable def c1246tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 619702007452452) c1246tlll c1246tllr
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x25a4539e0655400059e05df2d0001603658ce4e74900009f1d8ce740000242400004e7815150001400027cb400005df4c5010000205531404000009f4c5010000000021405d25a9e0665440052d39e05d50014e9e0365740000205421404539d00000909
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 512758968116548) c1246tll c1246tlr
noncomputable def c1246trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2633827d39dd4014e09f4e7751633827d39dd458ce8154e77539d2426658da4e749819963690053a05539dd498ce8154e775
noncomputable def c1246trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1400002c28e7494e78158d39d2400001c0a339d7d39c98114e7554e72606339d5539c98114e75f4e7260400054e78158d
noncomputable def c1246trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165549514463613) c1246trll c1246trlr
noncomputable def c1246trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x53a781775fc98ce4e781d6700538000275fc014e4e781d577496a7815453dd25a0027d14f263380002759ce74909f4da9e7498e78193a58e7498154da9e0058e780d3a5800059e054e4e00014009f393800058177ce4e7498c00993a5858ce4e781d37
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 24125983498) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91935091461469) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x7d39d54e74e78205df0027e78190026678179e05427d38154e780d000080000), (unpackWindows 11 3 6 0x1d2630058e339d14e75d25a2633858ce00538e749000140000), c1246t⟩
theorem c1246tlll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlll.values = true := by
  decide +kernel
theorem c1246tllr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tllr.values = true := by
  decide +kernel
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 619702007452452) c1246tlll c1246tllr (by decide +kernel) c1246tlll_closed c1246tllr_closed
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tlr.values = true := by
  decide +kernel
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 512758968116548) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trll_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trll.values = true := by
  decide +kernel
theorem c1246trlr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trlr.values = true := by
  decide +kernel
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165549514463613) c1246trll c1246trlr (by decide +kernel) c1246trll_closed c1246trlr_closed
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246trr.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 24125983498) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91935091461469) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 16654693547
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc403f10cfc733f1303f3c0fc00000f000003f00031
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f3c33bf0ce300ff30320c0f7303d0c0c830ce
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 20494693547
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc7ffc00c7cfcfcf00fc0ff3fc0f300fc00300000f003f003303c3c
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff3f38ff2333b03f3cc8ffd30c8f3d30f433d33f4cf2
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 23054693547
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00c43f103f3cfc0003c00f0f03fc
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f3b03fc3fcff23ff4c3233c8cce
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 10270693547
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x310ff3ffc03f3c3cfcf3cfcf303f000303c000000c003c03fc0
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830f3fc8f3233c8cce00c8cfd3ff4c3d0fc403d3cf4c32
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 23070693547
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x310ff3ffc03f0f3cfcf3cfc30f03c0ff03f000003c00f303c3c
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f3fc80f233c8cce30c8cfd3ff4f3d0fc4c3d03f4f32
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 1326693547
noncomputable def c1252tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b6157d56f2ed855f55bc2b6137d56f0ad800535bcbb60014d6f2ed84df55bc000137d5e52ed800003080000014de51b7480001000000000040005480001002b600000c2000055f5794
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28a6fab52b6e29bead4adb80029a50000fabca0400280029a5bb6e000a695b76d5f57dc00000008a05b76cdf57dc6dda014df70056cdf57dc015b57d5f700000a6f281
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220008924) c1252tll c1252tlr
noncomputable def c1252trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2edb800049a2b6e014dab8002800048a015afaaef05b76beabbc12b6e0001269b768006bc1015a29aef06edbbeafab5000afabead4adbbeafab5015a001af05b768a6bbc1
noncomputable def c1252trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56beaf8576ddafabe15c0568a6f857015a000a13db76800284f6dda29be15c00280536be000b37d5af8adbd5f56ae2b6f37d5abaedbcdf56aebb6f57d5ab8002d5f56be
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220017854126) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220028455605) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x157d66fa80537d5e29bc0010000), (unpackWindows 6 3 5 0x2edb95b76dda02b40028000), c1252t⟩
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tll.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tlr.values = true := by
  decide +kernel
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220008924) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trl.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252trr.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220017854126) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220028455605) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 2606693547
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc7c03100fc7c0fc00000f000003f00031
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0fe3c03f30320c0f7303d0c0c830fe
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3886693547
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3c3ff03303ccccf0f0c00000330003c000f3c0
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f4003100fc733fccc3f00cfccf3f33ffc
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cbcffdf00cbccfd0ccf43f3df03f7c3fd
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cf00f3cc3c30fef33cbc3f2f3fc83cfe
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 7726693547
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc7ffc00c7cfcfcf00fc0ff3c3cff00c3cf300000f003f000f00f3c
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3ff8ff233fbc0f3cc8ffd30c80fd30f4f3d33f4cf2
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 9006693547
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f4c3233f80310003c0003f03f1
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 14126693547
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4c3d00c4ffcfff0331f3f00fc33f03c00003c00f0f03fc
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe3fc8cfef0ffffd30c83fd33f7cfd3ff4cf2
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 15406693547
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0cc43f100c4ffcfff3c31f3f00fc33f03c00003c00f0f03fc
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3ff8ff233fbc3ff0cbffd30c83fd33f7cfd3ff4cf2
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 16686693547
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b52f9c66d0054804f9b44b52013e6d0054be719b40000013d6500003e715940000000040005380001004b4e00004000004671594
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5a27ce295a96800279d000a27ce294a9689f38a5000138aca04002800279d4b5319c66d00000002281000027aca04a96800279d
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22756661684) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a5a013d338002be714ae000b19c52b8a96804f4ce2a5a0000e29a96800038a2a5b38ce295a96ce338a5000a0000e28002804f4ae
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12d4ce336c7015227cdb1d2d489f36c7015338cdb1c05480026bf6a5af9c5338a96c6714ce6a5b19c53392d480026bf
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727659779278) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753088677) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cc4f9c6717ce2013c0010000), (unpackWindows 6 3 5 0x1a96952d4b5202a40028000), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22756661684) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727659779278) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753088677) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 20526693547
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f03c00003c00f0f3cfc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0fcc3233c83fd30f4cfd3ff4ff2
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 21806693547
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8ffd30c8ffe30f40310fc40fc0003c000ff0cfd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23086693547
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f4c3233f80310003c0003f03f1
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 10302693547
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x310ff3ffc03f3c3cfcf3cfc3f00cc0f303f000003c000303fc0
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cf3fc8f3233c8cfe30c8cfd3ff433d0fc4c3d3cf4332
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 23102693547
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f03c00003c00f0f3cfc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ffc3f23fc8cfe3ff4c3230f4cfd0ff4cf2
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 2574693567
noncomputable def c1265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f30c00003c000303c3c
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7f3100f733100c70310cc4f31
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1265tll c1265tlr
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033cfce0f3b3ceff38cce3fcbff20fc8c3233cbcf2cfcbcce
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tll.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tlr.values = true := by
  decide +kernel
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 15374693567
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc320fc83ce33f00310003c0003f0c3d
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 222693567
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383030fc8c3203c80ce00c4cfc3ff0c3c0003c0003f0c3d
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 414693567
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c3f20f38c3230f4f3d3cc8ffc03f0cfcf300000f003f00ff00031
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 478693567
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c3f20f38c3230f4f3d3cc8ffc03f0cfcf300000f003f00ff00031
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 606693567
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff00fc33f3cc00003c00fc03fc0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3ce000cf3230f4f3d30c83f2
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 1182693567
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0f3c03f0cfcf303fc00003c00fc00c3c
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330fc80ce0f38f3230f4f3d30c80f2
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 1246693567
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfc3ff3cc00003c00fc03fc0
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3f23cf4c323cc83ce
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 15406693567
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe33ffc3d30c83f233f00310003c0003f0c3d
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 126693567
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c330f4c320fc83fc3ff00fc0003c0033f0031
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 254693567
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c330c83f203f8ffc00c40fc0003c0033f0c3d
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 446693567
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3fc003f3f000003c000c03cc0
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3f20ff8c3200c4c3d3cf4f32
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 638693567
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfc3ff3cc00003c00fc03fc0
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0c3f23cf4c323cc83fe
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 766693567
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccc3d30c83f233f0ffc0003c0003f0031
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 830693567
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f330c8cfd3ff43f200c43fc3ff00fc0003c0033f0c3d
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1214693567
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccc3d30c83f233f0ffc0003c0003f0031
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 1278693567
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccc3d30c83f233f0ffc0003c0003f0031
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 65893587
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330f4c3203f0000f000031
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 5249893587
noncomputable def c1283tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0c3300ccc0f330300c000000f000003000cc0
noncomputable def c1283tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf03c3c00cf0303c03f303fcc000f00c3c0
noncomputable def c1283tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c1283tllll c1283tlllr
noncomputable def c1283tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fc3fcf3ff3c003f0f33cfcf00f03cfc0f3f33c
noncomputable def c1283tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f0ccfcf33f00cfcf03f0f0fcfc3f30cfc
noncomputable def c1283tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1283tllrl c1283tllrr
noncomputable def c1283tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62400) c1283tlll c1283tllr
noncomputable def c1283tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331c0cc4c331f0cc700313f3f3fcfc000c40331
noncomputable def c1283tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc7cf310fcc70f313ccc7f33103cc4cf31
noncomputable def c1283tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1283tlrll c1283tlrlr
noncomputable def c1283tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf7033d30cf7303dffcc4003d0c0f4033d
noncomputable def c1283tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf4cf3df3cf40f3dcccf4f33dfccf70f3d
noncomputable def c1283tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1283tlrrl c1283tlrrr
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1283tlrl c1283tlrr
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c1283tll c1283tlr
noncomputable def c1283trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfdf03f40cfdc33f700fd3fcf7ff3d003f4c0fd
noncomputable def c1283trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c83cf2cf3c8f0f20c0c830f2cc3cbf0f2
noncomputable def c1283trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c1283trlll c1283trllr
noncomputable def c1283trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc030f00030030ff3f20cfcb33f23cfc80003
noncomputable def c1283trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0c33c3ccf0cc3c3c330c03c3c0f0fc3c3
noncomputable def c1283trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c1283trlrl c1283trlrr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1283trll c1283trlr
noncomputable def c1283trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc0c3cc30ff0c3fc00f0003f000f3003c030f
noncomputable def c1283trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc0cf0c33f00cf33c3fcf0f0033cc0cf
noncomputable def c1283trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200463) c1283trrll c1283trrlr
noncomputable def c1283trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33c3ccfcf33ccccffc33c0ccfc333fcccf
noncomputable def c1283trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc3cf00f3f03cf30f3c33cf
noncomputable def c1283trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261327) c1283trrrl c1283trrrr
noncomputable def c1283trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c1283trrl c1283trrr
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259011) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1283t⟩
theorem c1283tllll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tllll.values = true := by
  decide +kernel
theorem c1283tlllr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlllr.values = true := by
  decide +kernel
theorem c1283tlll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c1283tllll c1283tlllr (by decide +kernel) c1283tllll_closed c1283tlllr_closed
theorem c1283tllrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tllrl.values = true := by
  decide +kernel
theorem c1283tllrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tllrr.values = true := by
  decide +kernel
theorem c1283tllr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1283tllrl c1283tllrr (by decide +kernel) c1283tllrl_closed c1283tllrr_closed
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62400) c1283tlll c1283tllr (by decide +kernel) c1283tlll_closed c1283tllr_closed
theorem c1283tlrll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrll.values = true := by
  decide +kernel
theorem c1283tlrlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrlr.values = true := by
  decide +kernel
theorem c1283tlrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1283tlrll c1283tlrlr (by decide +kernel) c1283tlrll_closed c1283tlrlr_closed
theorem c1283tlrrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrrl.values = true := by
  decide +kernel
theorem c1283tlrrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrrr.values = true := by
  decide +kernel
theorem c1283tlrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1283tlrrl c1283tlrrr (by decide +kernel) c1283tlrrl_closed c1283tlrrr_closed
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1283tlrl c1283tlrr (by decide +kernel) c1283tlrl_closed c1283tlrr_closed
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trlll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trlll.values = true := by
  decide +kernel
theorem c1283trllr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trllr.values = true := by
  decide +kernel
theorem c1283trll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c1283trlll c1283trllr (by decide +kernel) c1283trlll_closed c1283trllr_closed
theorem c1283trlrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trlrl.values = true := by
  decide +kernel
theorem c1283trlrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trlrr.values = true := by
  decide +kernel
theorem c1283trlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c1283trlrl c1283trlrr (by decide +kernel) c1283trlrl_closed c1283trlrr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1283trll c1283trlr (by decide +kernel) c1283trll_closed c1283trlr_closed
theorem c1283trrll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrll.values = true := by
  decide +kernel
theorem c1283trrlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrlr.values = true := by
  decide +kernel
theorem c1283trrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200463) c1283trrll c1283trrlr (by decide +kernel) c1283trrll_closed c1283trrlr_closed
theorem c1283trrrl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrrl.values = true := by
  decide +kernel
theorem c1283trrrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrrr.values = true := by
  decide +kernel
theorem c1283trrr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261327) c1283trrrl c1283trrrr (by decide +kernel) c1283trrrl_closed c1283trrrr_closed
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c1283trrl c1283trrr (by decide +kernel) c1283trrl_closed c1283trrr_closed
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259011) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 11649893587
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc7cfcfcf00fcfff03c0ff03f000003c00f303c3c
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c3c30c3cf3233c83fd3cf40fd30c8ff2
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 18049893587
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfc3f3f3ccfc3c3f00cfc0f3f3f3c0003f003c000000f0003cf03c0fc
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03f40cfd3fcf7ff3d003f7303d0fcf40f31000c7c0310c0f73f3d
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcfc30ff3c0fff03f3fcfc03c33cf0c33f20c0cb3032fc00ff3c3
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fff0ffc33ffccffcfcffff3fc3cff3c3fff0ffcf3fc03ff
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 21889893587
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3f3ffc00c7c3c0003c000f000fc
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fccf203f43fd30c8ff2
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 197093587
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cc3200380ce03f00310003c0000f0c3d
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
