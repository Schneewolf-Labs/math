import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c185M : Machine 4 := unpackMachine4 10371131257
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433dc307301030403d3330c0c3c30f3000c0c3033c3001
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33cc80c3330cc320cc83fd03f70fdcff7332
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 20611131257
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3073fcc3000733cccc33033cc0ff33300cccfc03ff000fc00030cc0c030f00cfc030cc
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff0330c00ff00cc83032cc0c80f3203ff403fd30ff40f3d300f4033d303f4cffd
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23171131257
noncomputable def c187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f433dccf73c1cc040c1c30403d
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c187tll c187tlr
noncomputable def c187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23cc83f2cfc83320ff73fd30cb332
noncomputable def c187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c30ccc30f0cfc3
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tll.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tlr.values = true := by
  decide +kernel
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trl.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187trr.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 137531277
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f7000100307300c000c330300c3c030cc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c30c3cc30c0332303f403fd300c8c00e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 143931277
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x7300c0c33330cc0c3c330f0000c03030cc0c0300c
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c33d003f700fd300f4033dc0304003dc00f7033d
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000f033230cc8c00ec00c8c032c0ff4c3fd000c80332
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc3c330cccc30f30f30c3c030cc0c30c30c0cc3
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 150331277
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03dcc03030cc0030430f0000c03030cc0c0300c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33003830c3cc30cc032003f4c0fd00ff40332
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 153531277
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f7300100004300100304300ccc0333030000c030300c3c030cc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30c0cc33003800c30c30cc03200cc803fd003f4c0fd000c8000e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 182331277
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300ff40332300f800c1000c030f00c330033d
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 185531277
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c033e30cf8033200cf403fd300f80cc10030430c10c33000300c3c03cf00f3303cc1
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1411131297
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c0330c0c3fc000c0c300f033c033000c0c303cc03f0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dcf0403dc0f40c1c3040010f30fcc0c043c1
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f3033cc8003c00f0320ccb3fdc3f43fd00cb332
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3c3c30ccc3cf0c30f
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c194tl c194tr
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
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 3971131297
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cc0c033300c0c33030f0000c03030cc0c330f0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdc0cf4c33d003f4c03d0030700c1c00f4033d
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00300ccb033230ccb003200ff703fd30ff4c032
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c3cc3cf30f0cc30c30f30c30330cccc3
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 7811131297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f430ccc000400c10c3c0300c000c03030cc0c3300c
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c30c3cc30c0cc3300c80332003f4c0fd00ff4c003
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 10371131297
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4f0c3330cf000c0c303cc0c0c
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f703d03070c100f433d
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c197tll c197tlr
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f30f033ccc3030f0c3c03f003ccc8f3230cb3fd00cb0320ccb303
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 20611131297
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00ff403320330c00c1000c030f00c330033d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 23171131297
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c04f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0f433dc3043c100f733d
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030f3f23fcb0033cc8cf2c0c8332ccc83f2
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0f03f330c3c3cf0f33f
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 134331457
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c03f003c30f033c33303cc0c3000c3030f0c3f30
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf004cfcf3f0ffcf0f0f3c3fc3ff030f3f3c
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13296) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d03f403df0f433d0f04fc10304cc1f307fc1
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e030fc0e0c38f0efff4332f3f43fd3ff4c0e
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13296) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 143931457
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0007f03c0c3f030f0000c33030fc0c3303c
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f4033d303f7c03dfc00400c1300f4f03d
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c201tll c201tlr
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330cf0c3fc30c30c33000fc003cc30cf00e0c03b300ef00cbf0fd00ff4c03200ccbf00e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 150331457
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c33c3cf000f0f3000c0c30f0c3f30
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c013c07cfc3cf3f3c33f0c01
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f433df30403df0f7f3d
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc38c0efff4332003bc0e
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 153531457
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfc3cf3f3c33f3c01
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c203tll c203tlr
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0efc38c0efff4332f0383fd33f7cfdfcf4c3df0f433d03f4ffd
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 156731457
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cf0f3c0f3000c0c30f0c3f30
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfc3cf3f3c33f3c01
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fdf0f433dfcf4cfd
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0efc38c0e00c8332003bc0e
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 182331457
noncomputable def c205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c33c3cf030f0f3000c0c30f0c3f30
noncomputable def c205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307cfcfcf00fc33f3c01
noncomputable def c205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c205tll c205tlr
noncomputable def c205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3d30f7c3d0cf7f3d
noncomputable def c205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf3efcf8c3e3ff7ffd0ccbc3e
noncomputable def c205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c205trl c205trr
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tll_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tll.values = true := by
  decide +kernel
theorem c205tlr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tlr.values = true := by
  decide +kernel
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c205tll c205tlr (by decide +kernel) c205tll_closed c205tlr_closed
theorem c205trl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trl.values = true := by
  decide +kernel
theorem c205trr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205trr.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c205trl c205trr (by decide +kernel) c205trl_closed c205trr_closed
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 185531457
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc04cfc3cf3f3cf3f0c3c33c3cf03cc003030c3c30fcc3c3c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcf8c3efff4332f0f83fd33f7cfdfcf403df0f433d03f4ffd
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 188731457
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc100f7f010307cc13ff3ffcfcf0cfcf3f3c01
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8ffdfff433233f7cfd0cf7f3d03f43fd
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffefff80c333fbcfe3cfbf3e03f83fe
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 169531477
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c03fd00cc8f03efc00400c1000c030f00c3f0033d
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 182331477
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc300ff403323c0f800c1000c030f00c3f0033d
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 188731477
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203fc8033d00ff40ffd0cff03ffc000c030f00c3f000c1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c3ffe3fff80cc30cff8f3fe0c3f8f0fe00ff80ffe
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 2 3 2 0xc0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 7811131497
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1300f4c33c0c3f3c0010c0f3303c000c330300c3c0033c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f30c30330cf00f00cc8f003303f403fd3c0c830c3
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 9091131497
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcfc3c0f03cfc0f030f0000c0f030fc0c0f0f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf7f03d00cf4303dfc3f3c00100304f03d
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320cff4f3fdfcff7f0fdfccf430fd3c3f403fd
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf00f00ccbf0030330ff00f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 20611131497
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f00ff403320330c00c1000c030f00c3f0033d
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 21891131497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f4033df000400c10c3f430fc3c3f0f03c000c030f0fc0f3f0fc
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff03f0330cf03f0c3fff03200ccbf3fd0cff4f3fd3c0cbf003
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 134339217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c3833d3f0403d0cc8cc13c040c10fc00300cc00f030043c1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 137539217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380c30cc833d00c800e3304f010304c0100c00010c0403d
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 143939217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0c00e00c83320c3803d0304cc10c040300004c013c0433d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 150339217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e030c33d0cc800e0304cc100c0c013c0403d
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 153539217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e030c3320cf403200380c13304c0100c00013c0403d
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 156739217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380c300c83320038cc100f4f0100c0c01030433d
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 159939217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc30c380030cc833d00c800e3304f010304c0100c00010c0403d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 7852739217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3304fc100f4f0100c033030040c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 20652739217
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf43c13f0403d3c040c100c03f03004cc1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cf80c303fcff20cc8f3233c803e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7855939217
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3040cc1cc30400c10c304f0c130004f330fccc03330000c00330cccc33001
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd3ccf4333dcccf7f33d30cf7c03d00cf7fcc1cf304fcc1300f7c33d
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfb333e30cfbc03e00cfbc33e00cc83032cc0c8fcfd0f3f73cfdff3f4c03e
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cfff30f3cc33f30c00cf0330cf0c3fc30c30c3fccfb3003cc30c3cc3
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249085) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249085) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 182339217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80c30cc803d0cf403e0f040c13304c0100c00f03c04fc1
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 185539217
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030c33d0cc803e0304cc100c0c013c0403d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 188739217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f304f0100c0c01f007f01
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f433d00f4c3df0f4f3d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e00f8c3ef0f80f23ff7ffd0cc83f2
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ffbffe030fcfefcf80fe33f83fe
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 191939217
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e030c33d0cc803e0304cc100c0c013c0403d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1411147237
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040cc0f300c10fc000c00c033003c030c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320cf4c320cc8cf2
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1411147257
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf430103040cc00c000c0c30001
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1411147297
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c3c80cc30003c033d000c000cc003040332
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1411147337
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf200f40cc030400c00c03300c3033d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1411147357
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf430103040cc00c000c0c30001
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033cf3200c8c320cc8cf2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1411147377
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf3cc8c320cc8cf20cf40c100f430c00c000c0330032
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 1411147397
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0c040c100f40cc00c000c0c30001
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c0c3033ccf230c83323cc8003
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1411147537
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103f03fc030403c00c00f00fc033c
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320cf4c320cc8cf2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 1411147557
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f040fc00c003c0cf03fc
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033ccf230c83323cc8ff2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2726347217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ff03e0330c303e00cc830f23c0f8f0fd003f430fd0030400303c0c3f03000cf7f0fd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 3990347217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf030c0cf0c38cf200380ce0cc833d30c80c100c033000f4f32
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 4022347217
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200f433d30c80c100c00f00fc03c1
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff80c3033c33e33c8ff200f80fe
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 5251147217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320cf403230c80c100c00010c0403d
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c0c333c80030c0c00f
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 7811147217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c33d30c80c100c033000f4332
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 9091147217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c833d00c80c100c030100f4332
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10371147217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc803d00c00c10cf4f32
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 11651147217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c0ccf23fc80c30cc833d30c83c100c00c100f4f32
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 14211147257
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc30403dc0f7001cc04f0c00c0c0c33300c1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccc303ff0ff33c80c30ccb3323ccb0c3
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 14211147337
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0c303fcf3230c833233c803d33300c10c300300030c0c3c3033d
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 14211147357
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c30cf40c100f4f0c00c0c0c3330c32
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14211147537
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c13cf00fc00c03f030f0cfc
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc80c303fcf320cf4c320cc8cf2
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 14211147597
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33c83323cc80c30cf40c100f4f3c00c0c3c33f0c32
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 15526347217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc300ffcf03e00cc830f2fc0f830fd3c3f400c1000c3f03000cf7f0fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 18051147217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8f32fcc833230cbc32ccc833d00f703d0304030c007301c30733d
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fff3fc3ffc3fff3f03fccfff0ffcc330ff0c3fc0c0c3330cf3f
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 20611147217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c80c330c803d0cf40c100c03f00f04332
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 21891147217
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff23cc8cf2030c33d30c83c100c00c100f4332
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1411155237
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303200cc8c33d00cf7033d0c0c800c1c0307000c000c0000c30004c03d
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c330ccb3003cc30cccc3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1411155257
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf403d03070c1c0f70010c0430c00c000c0007301
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3330cf32300c332c0c8c32ccc8f03
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1411155277
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320c0cb303230cf4033dc0cf40032000f400c1c0307000c000c0000c30004c03d
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cf0033f00cf0f30f0cc33330f3cc3cc30f00c30c30f300330cc830030030c0cc3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1411155297
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4032c0f70c100f433dcc070010c0430c00c000c00040c1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33c0c0c3330c003300f33230c83323cc8303
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1411155357
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733dc30403dc0f7001cc0430c00c000c00040c1
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3330cf32300c332c0c8c32ccc8f03
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1411155377
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf403200f703d0cf7301030430c00c000cc0070c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0c3c30ccc33cc8c0330c8332ccc8f03
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1411155397
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4032c0f70c100f433dcc070010c0430c00c000c00040c1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f0c33c0c0c3330c003c00f33230c83323cc8c03
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1411155477
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303200cc8c33d00cf7033d0c0c800c1c0307003c000c0003c30004c03d
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c330ccb3003cc30cccc3
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1411155497
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1411155557
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1411155597
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf70c100f703dc00730100c003c0cf00c1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3330c0cf300cf030ccb3323cc80c3
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 3974355217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccb303230cf4303200cc8c03d00cf400c1000c0c001c0307033d
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033cc0cf0f30f3cc30033c0cc3c330c30c3c003b3003cc30cccc3
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 3990355217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cb0fdc0cb33dc0f433d03f4cc103070c1c004030c0c0c30cc0403d
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cf0f033cfc3c30ccc3303cf03cc38c03003b3323ccb0f20c380c3
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 4006355217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcc040c1c304cf000c0c303cc3001
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb3fdc0cb0fd0cf733d03f43fd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030cfb33e300c03eccc8f32c3cb03e
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0cfc33cc0fc30ccc33f0cf0f
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 4022355217
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0730103070c133c0ff000c00f0c3c3001
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3fdc0c8c32ccf70fd00f703d0cf43fd
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f33ec3fb3fe00fb03e3ccb0f2cfc833e
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cfc33cccf3f0cc0f030f0c3330cf0f
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 7811155237
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f4c33d033f4c03d03304ccc100cf4c00103030cc0c0ccc0003000cc30330cccc000c1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333f330fcf30c330f0033c0cc30c30f30c3ccccb303200cc83332cc00c3cc3
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 7811155257
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0400c1330040301c0c040c0c330303330000c00330cccc0c001
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb303230cf40cfd333f40c3d330f4003d03304ccc1300f4033d
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f3303cc00c3c03cf00c3332ccccb3c32330c83c3200cc83003
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 7811155277
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8194000001004839911d59b8038e6447566e0102c80000040100839d58c4950838e756312540000000000c00021911d59b4000021d58c4950e38e75631254
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x38e38475665f4e6600001197500838475665f4838e11d5997d00839d59b5594838e7566d5652194000002c3400080031191d00021d59b5594e38e7566d565
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21940011d58bc00000c41c803660640000404c02190000d01338e4847567cc9981900011d426502c00047488021211d59f3220e4847567cc9940b00000803
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xe39511d58c6f39980011d599c021511d58c6f20e54475631bc83990047605b00839d59f392c838e7567ce4b38e39d59f392ce3990047605b
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 36329475659) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x47447560031000040000c0000), (unpackWindows 12 3 6 0x39981981938e64839900864865038e38838e00839940b000200000), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 36329475659) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 7811155297
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x31004865000000b0d38e39d58c495102c800000401419400000100400087563125400839d58c4950839911d59b400000000000c00021911d59b4038e6447566d00838e75631254
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe38e11d799750000000c41c08e6500001197500838475e65d4838e11d7997500839d59b5594838e7566d56521280011d7964e4a000475e5900021d59b5594e38e7566d565
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 34362956061) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x848475680cc839211d5a033008640003404c86500047562f39940011d58bd940b00000803000003107200c839211d79d826506400047508021211d79d8238e48475e7609941900001013
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x83990047507b38e64011d41ec021511d58c6f20e54475631bce39511d58c6f38e39d79d392c86500047566700021d79d392c020e75e74e4b20e39d79d392ce65000475667
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250216503943219) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 444249942334754) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x475e0047447560031000040000c0000), (unpackWindows 15 3 6 0x1941938e64839900864e39220e48021239940865038e38838e00839940b000200000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 34362956061) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250216503943219) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 444249942334754) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 7811155337
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30004cc01300300c0c330303330cccc33030000c0303000cc0000c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f4ccfd30cf400fd303f4c03d330f40cc100304c0c133304033d
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30c0cc3cf00f33030c30c3332ccccb3c32cc0c83c3200ccb3003
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f03f3c0fcf30c300fcc03c330f
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 7811155377
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc130304c00133004c301cccc00c0c000c003300ccc0cc0c
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c8c33d033f4ccfd030f4cc3d33304003d300f4033d
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303ccc0f30030f00f3c030cccb33320f0cb3c3200cc83003
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 7811155397
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0400c1300040c01330040c0c330303330000c00330cccc00001
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303230cf40cfd333f40c3d330f4003d03304ccc1300f4033d
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f3303cc00c3c03cf00f33320000c03320f0cb3c320ccc83003
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f330f0033cc0cf0f30f3cc30c30f30c30330c330f
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 7811155437
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d033f4c03d003040cc100cf40c3c330f03330000c00330cccc0c001
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3033c330f0f30f3cc3ccc3c30c3cc30c03320c0cb3032cc00c0cc3
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 7811155477
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3032033f4ccfd00cf40cc1300f4c33d300040c3c330f03330000c00330cccc000c1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccfccc3f3cc30cc3c00cf0330c30c3cc30f333200cc83332cc00c3cc3
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 7811155497
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304cc3c300073330000c003300ccc00c3c
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c80cfd333f4033d03304ccc1300f4c33d
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30f33030c30f300300cc83332cccc83303
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330f0f30f3cc30cc3c00cf
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 7811155537
noncomputable def c280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c030f0cc3c33330000c003300ccc000f0
noncomputable def c280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33004c33c30004cc3ccf3c0c03c030f0033c
noncomputable def c280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c280tlll c280tllr
noncomputable def c280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f403c130f040cc133c0400c130304ccc1
noncomputable def c280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff40cfd333f4cf3d00cf4c33d03cf4c0fd
noncomputable def c280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c280tlrl c280tlrr
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c280tll c280tlr
noncomputable def c280trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc83332ccccb3c320c0cb30320f0c80332
noncomputable def c280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c30c3cc30f3303cfccb3003cf00f3f03
noncomputable def c280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c280trll c280trlr
noncomputable def c280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330fccc3f300fcf30c33c3ccf0f3c0f
noncomputable def c280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33ccccf0f33f30cf0033cc0cf0c33c0ccf
noncomputable def c280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c280trrl c280trrr
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c280t⟩
theorem c280tlll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlll.values = true := by
  decide +kernel
theorem c280tllr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tllr.values = true := by
  decide +kernel
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c280tlll c280tllr (by decide +kernel) c280tlll_closed c280tllr_closed
theorem c280tlrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrl.values = true := by
  decide +kernel
theorem c280tlrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrr.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c280tlrl c280tlrr (by decide +kernel) c280tlrl_closed c280tlrr_closed
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trll.values = true := by
  decide +kernel
theorem c280trlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trlr.values = true := by
  decide +kernel
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c280trll c280trlr (by decide +kernel) c280trll_closed c280trlr_closed
theorem c280trrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrl.values = true := by
  decide +kernel
theorem c280trrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrr.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c280trrl c280trrr (by decide +kernel) c280trrl_closed c280trrr_closed
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
