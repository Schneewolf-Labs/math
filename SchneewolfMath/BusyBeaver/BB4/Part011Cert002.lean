import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c189M : Machine 4 := unpackMachine4 22913833467
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0152f127998154cbc3de747d32f2799d1f4cbc000f47d2e9279980005280000000040004680001003de60001420f798154cbc
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eefa3e93407baa8fa4dbcf2aa3e93733caa8fa4d01ee002a936f3c800aa4d0000aa3e8740003e8fa1d0008000a8d733c800aa4d
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccf2aa3e74b33c800a9d201eeaa3e74af3caa8f9d200080001a2807b80029d2ccf2fa3e9340003e8938200002a44e0af3c800a9d2
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9e6747d1f9cf7981547e79e660551f9cf79d1f47e70000015224c00381547dfbcf2fa3e74b33cbe8f9d2000147d120c003d1f47df
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33217378770) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246121351757) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3e8055002a3e8f551e00280010000), (unpackWindows 8 3 5 0xccf379e407bcf333de6001c0020000), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33217378770) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246121351757) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1163433487
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c800dc034032f0f00010000c0030f3001
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cef3c800ec038cce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1173033487
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d0cf0f3c0004cc03f003000000c003c00c3c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fccccf3f3ccfce00cccce0cc80f20f3bc33
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1176233487
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c000400d3300fc00000c003c00c3c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccfce0cc80f23338033
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1179433487
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c000400d3300fc00000c003c00c3c
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33338fce0cc80f20c38033
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1208233487
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d0f34f3c000400d3300fc00000c003c00c3c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf33ff80330cc80f233fbc33
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 424273547
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307001300703c0000c0000f0001
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8032330403dc0f7032
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 446673547
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc100f033c0004f000000c000c00cc0
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3300cf03030c03e0cf40320cc833e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 385873587
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330cf03030c3320cf4032300c00100f033c3c000003000300330003d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 565073247
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c070c10c04001c00730130330c03300f000000c000300f0c
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ccc3ccfb03e0cf8c03c3c833203cb33dc0f433d00c803e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 565073447
noncomputable def c199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfc30f0f3c03f30c03300f000000c000303cc0
noncomputable def c199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f7f01f30403d0c073010007001f004f01
noncomputable def c199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c199tll c199tlr
noncomputable def c199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03eccc80f2c3c8032c0c8f3d0cf733dfcf4332
noncomputable def c199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc033c0ff033cfbf3ef0f833eccf8c03
noncomputable def c199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c199trl c199trr
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c199t⟩
theorem c199tll_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tll.values = true := by
  decide +kernel
theorem c199tlr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tlr.values = true := by
  decide +kernel
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c199tll c199tlr (by decide +kernel) c199tll_closed c199tlr_closed
theorem c199trl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trl.values = true := by
  decide +kernel
theorem c199trr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199trr.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c199trl c199trr (by decide +kernel) c199trl_closed c199trr_closed
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 571473247
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0f8cf203cb0f2f3cb03dc00403df0300003000c0c0004032
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 571473447
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc007c0100f7c3c0000c0030f0001
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8cf2c0c80f2c3cbcf2
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 21057873247
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030100007000130004c0c00c03000c0000003000c0303300c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fc03c8c0f20c00c0032c00c8003d0cc073301c00f400f2
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 21057873267
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d3c0403d0c04001c00730130330c03300f000000c000300f0c
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fcf03330f03fc3cb33203cb032ccf40320cc8c03
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 21057873447
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301000f40cfc00004f00100300f0c0000003000cc000303c
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfcf0c3000ffc03f003c830030ccf40032f00cb3003
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 23617873227
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf70013007c013033c0c00030003000001
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3c8c0300ff0f200cb03203c8cf2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 23617873247
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccf203cb0f2f3cb03dc00403df0300003000c0c0004032
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 23617873267
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f700100f7c0c0000c003030001
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fccf2c0c80f2c3cbcf2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 23617873287
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc03000403d0000c003030032
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 23617873447
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc007c0100f7c3c0000c0030f0001
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fccf2c0c80f2c3cbcf2
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1038673267
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc070cc0007001c300c0c0000c0003000cc
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0f2003803300cb0323c0403dc0f40f2
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 3585873387
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c03330003c0cf2000c800f20c0cc03010033000010c03000000c0000cc00cc30003d
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 16385873387
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc33300c0cc300cc0000003000cc000300c
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc07300100c040001303300ccc333303001
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8c032000f4c03d000c800f2
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc03f030ff3333cc0cc03330cccc003f
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1029073547
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3300f40320038001030403c0000c0003f03c1
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1032273547
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f403203380010000c0003f03c1
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1035473547
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce00043c10000c0003f003d
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1045073547
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040fc0ff00013c00cc00000c000c00fc0
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc0ce0cf40320cc83ce
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 3585873587
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fcc3f0cfccf00fc00000c000f00c3c
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf403dc0f433d0c073013ff0001c004f01
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3f2cfc8c3300c80f2c3f43fdcff70f2
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cfcfccff3303f0cf
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 16385873587
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0ffcf3f30fc33f03fc30f0fc0ff003c00000c00cf000fc
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf4c3d00f703df0f73013c07c0100070010c07f01
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc3f203cb0f2cfcbffd00cbcfdfcf4cfd3ff7032
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc3ffcffcfffff3f0ff3f3f3cc3f33fcc0ff
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 24149073207
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff400100f433d3c00cc00000c000c00fc0
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcff330fcf3f30ccf330cc80ce0f38cf3
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 25416273207
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff43c10000c00000403d
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0f38c330fcc0ff
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 25419473207
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff30cc0ce0f383f300c803d03f40010000c000f0400e
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 25429073207
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd00c833d0f0403d03f4cc03f003000000c003c00001
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30fcf3f33fccf30fccc3303383ce3cccff3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 25448273207
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203f80fd33f4ffd0f0403d0000c000004c3d
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc330fcc0ff
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 25451473207
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0f803233f7cfdf0cbc3d00f4c3d00040003003c000f040fd
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccc33f0ccffef3f83fefff8c3f
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1173073207
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4fc00004f000000c000c00cc0
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc3ce00c83320338c33
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1176273247
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec3380f2c0f4032c3c8f010c0730100040003000c0cc00403d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1176273287
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc33f3c80f233c80ce00f40010c04c0c0000c00f030032
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1176273447
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc040010000c0030f3001
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3c80cec33b03200f703d00c80f2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1182673227
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3d0cc0733010c007330c000073001cc030c0c033300300000000c000cc000330c
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0ccccce0c0cc033330338ccf200338c0f2000c8c032033c80cce
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1182673247
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x1ccc30f30cfcc33f00c0000030003c030330c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2000cb00320c3c8003df0004c0c1f0307003d
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf20f3cb3cf23f3c8ccf2fc3c80cf2c33cbccf2
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33300ccf033330ccfc0330033b00ce300cc3033
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1182673267
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300c80001000f4c03dcc030330c000003000cc003330c
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc3033cc0cc0333303380cce033c8ccf200338ccce
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1211473247
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f8ff20fcb3f2ffcb03dc00403df3300003000ccc0004032
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1214673227
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f40032c0007f3cc00004003dccf33c0cc0cf33000c00000300030330f3cc
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fcf00fe0c0cf03f3fffcb3ff23ffcbcff2c3fc8cff20ffc800fe
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1214673267
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803d00c8fcc0000c003330001
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fe03fb0fe0ff8c33
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8897873207
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4fc00004f000000c000c00cc0
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3033cf3300c833230cccf3
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 10177873247
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc33033c0f2c0f4032c3c8f010c0730100040003000c0cc00403d
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 10177873267
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc040010000c003033001
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc33033c0f2c0f4032c0cb0f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10177873447
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc040010000c0030f3001
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3c8c33033f03200f703d00c80f2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 17870673207
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038cce30cbc3d00c8c0ec0f700100f7c000000c000004c3d
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03ffcf3c0ffc33c0ccc3333cf0ff
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 21697873247
noncomputable def c240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccccf00fc00000c000f00c0c
noncomputable def c240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3c0403dc0f43013f30001c007301
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c240tll c240tlr
noncomputable def c240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcb3fd03f70fd0ff4032
noncomputable def c240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff33ccff330ff0ff
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c240t⟩
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tll.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tlr.values = true := by
  decide +kernel
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trl.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240trr.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 21697873447
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff03fc33f3cfccff0fc0ff003c00000c00cf00c3c
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf4f3dc0f7c3d0cf4f01fc04301c007c01cc0403d
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33c3c83f2cfc8032c0c8ffd33f7cfdfff40f2
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ffff3f3ccff3f0fccff
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22984273207
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80ce30cc3c10000c00000403d
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22987473207
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0338c330f0403d0000c000004032
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22997073207
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40010f0403d3c00cc00000c000c00fc0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff303fcc330cc80ce0f38f33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 23016273207
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff33fcc3300c80fef0cc03d30f40010000c000f043fd
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 23019473207
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3df0f43fd00043c10000c00f00003d
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cc0ff33fc0fe00cbc3230f8c33
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 24257873227
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4001c004ccc0000c00c033ccc
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3303fcff200c83f2cfcbff2
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 24257873247
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fcff20fcb3f2ffcb03dc00403df3300003000ccc0004032
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1889247
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00100c07300c000070001c0300c0c000000300000300300c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb0032003cb00f2000f7003d30c043301ccc040032
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1889267
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30010c04c0c3c3000103030c00000c003c00cc0
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0320ccb3320cf733d3c0403dc0f4032
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 65889287
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3301c0043013c30c0c0c3000133000c0c3003000000c003c0000c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c30c0c003c00f30303c80320cc833d00f703dccf70f2
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 129889287
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc07300c000070001c0300c0c000000300000300300c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c00f2c03c8c0f2000f7003d30c043301ccc040032
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197377) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197377) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 193889287
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c07300c000070001c0300c0c000000300000300300c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000c00f2c03c8c0f2c00f400320cc073301000f70032
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 257889287
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c07300c000070001c0300c0c000000300000300300c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300033000f00f2303c80003c00f400320cc073301000f400f2
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 385889287
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03d00c80f230300010000c000300301
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 449889287
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc070013c3000130070c03300f000000c000300c0c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0f2ccc80f2c00c032c0c833d00f703dccf4332
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 3073889287
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cb00300c803d30f4c320004c0c0333c000000c000300301
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 4353889287
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03cb00300c803d30f4c320004c0c0333c000000c000300301
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 12033889287
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c003c00cc3230f403203c8301033000103000003003c00303003d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 17153889287
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03cb00300c803d30f4c320004c0c0333c000000c000300301
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 24833889287
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0403d0330c0c3c300013303f000303c000000c003c03cc0
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0c3c00f303c30c3323cc80320cf4f3d30c80f2
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 3137889287
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00c80f2c00c0010c040c00000c00303003d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 4417889287
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00c80f2c00c0010c040c00000c00303003d
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 10817889287
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f00c80f2c00c0010c040c00000c00303003d
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 15937889287
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3dcc04f013004001c00430130330c03300f000000c000300f0c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc30c03fcc0f003300cf0303c8332ccc80320cf733dc0cb0f2
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 17217889287
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff003300cc3230f403203c8301033000103000003003c00303003d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 23617889287
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f00c80f2c00c0010c040c00000c00303003d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 705889287
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc073013c30001c0070c03300f000000c000300c0c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3cc0f2c3cb033ccf403200f703d0cf4332
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2049889287
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000fc0c3cc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 4609889287
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000fc0c3cc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 5889889287
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300ccf300300c333000cc0c33003cc00c30300c03030330000000030000030330c0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c04c301cc00700010c0040301333300cccc333300ccccc3000cc303300001
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f2cccf4c33d0ccf4003200cf4303dcc0f7003dccc04003d300f7033d
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003c0cf3333cf000f003cc0033300cf0cf2303c80cf2333c8c0f3
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8449889287
noncomputable def c272tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f574b00006619810226401574b08996615d2c000001660413258059810000000004016438000100011200004000007599810
noncomputable def c272tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12e4805ef584b92000bd612e48b30f584b93ecc3d60044fbd98382265ef574b00448bd983801130f660e0044e61d648
noncomputable def c272tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897569068) c272tlll c272tllr
noncomputable def c272tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f599a0044fb30964226401599a089966166680112000a590044c3ac9644b922f7bd612e4c3def584b93ef7bd600448b30964
noncomputable def c272tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x243acca500010cc08064b20002c9d0008000b2940000b302012265ef599a13258000201000000088040003330201
noncomputable def c272tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897571432) c272tlrl c272tlrr
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298395164504) c272tll c272tlr
noncomputable def c272trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c96000ab940448acc74901130b31d24044facc749225d0f7b2948977bdeca5225c017b294897661eca5225c2f7b2948990b30ead
noncomputable def c272trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89700564b24c97ecc2bd64b2000038200080001229325fbdeae54c97987ab953258bdeae54c970f7ab953258b30af5
noncomputable def c272trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315736775397) c272trll c272trlr
noncomputable def c272trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22642f6570c899000058b226598756cc89900595c30008016530800275994c2225c2f592c889743d64b2225def592c800266194c2
noncomputable def c272trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x132d7bdeb574cb5987ad5d32d0bdeb574cb50f7ad5d32d7b30b572265ef6570d32d0002b574cb42cc2d5d32d005eb57
noncomputable def c272trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590897583555) c272trrl c272trrr
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590396613810) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 666045605) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x3def43de17bd987802f661df7b30f645ece619eb320167deb43d617ad985802b7b3016610eb00010000), (unpackWindows 7 3 5 0x44c8897264b011325900020000), c272t⟩
theorem c272tlll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlll.values = true := by
  decide +kernel
theorem c272tllr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tllr.values = true := by
  decide +kernel
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897569068) c272tlll c272tllr (by decide +kernel) c272tlll_closed c272tllr_closed
theorem c272tlrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrl.values = true := by
  decide +kernel
theorem c272tlrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlrr.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897571432) c272tlrl c272tlrr (by decide +kernel) c272tlrl_closed c272tlrr_closed
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298395164504) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trll.values = true := by
  decide +kernel
theorem c272trlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trlr.values = true := by
  decide +kernel
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315736775397) c272trll c272trlr (by decide +kernel) c272trll_closed c272trlr_closed
theorem c272trrl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrl.values = true := by
  decide +kernel
theorem c272trrr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trrr.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590897583555) c272trrl c272trrr (by decide +kernel) c272trrl_closed c272trrr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590396613810) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 666045605) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 9729889287
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc0cf3030cc0cc3000cc03330300c03030330000000030000030030c0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc07030130007300133004cccc00007330ccc030330c303330001
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb0032c0cf4c33dcccf4c03dcc0f4003d0cc073301c00f4033d
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003f030f300ccc0f3333cc0cf2c33cb00f2c0cc800f2303c8ccf2
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 11009889287
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44fbd9648011398759208997bd5d2c226598574b089943d5d2c01130f659213258059810000196660400448000100000000004016438000100000001660400007599810
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92c8000b2740020002ca5000000088040000b302010000ccc0804044fb2c96401130eb2591327fbdef584c9f987bd61327c3def580112000a5913258000201
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316284993368) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8000122800200594c24c97ef7ab953258b30af592c80000e088997bdecbd4c97987ab94899661ecbd00090eb32948990b30ead22650f7b2f5325c3deae5
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cb50f7ad5d32d7bdeb57226598756cd32d0b30b574cb5987ad5c899000058b22650f656cc89943d67ea0009d66530889966167ea2265ef59fa88997bd95b3
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 643404994) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 666029221) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3def43decc3d9877decc3d9eb33966402c8b308759ecb00010000), (unpackWindows 6 3 5 0x899264b011325900020000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316284993368) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 643404994) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 666029221) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 12289889287
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0cc3000cc00f30000c0000003000cc00030c0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc040001cc004c0cccc030330cccc30cccc
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2cccf40032300c8033d000f4c03dcc0f4c33d
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c3cccf3c003ccc33033c8ccf2300ccc0f3
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 14849889287
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333003cc0cc3000cc0c330300c03030330000000030000030030c0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c040001c00073001ccc30c0cc0c033300c0cc30cccc
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333d000c8033dc0cf4c33dc00f4c03d0cc073301000f7303d
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003fc0cfcc033303ccccf3033cb0cf2003cb00f2303c8ccf2
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 17409889287
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0c0300c0c0f0300f000000003000cc00000c0
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c0f3033cc03f300ccc03c3000cc0c3303ccc0
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c277tlll c277tllr
noncomputable def c277tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccc0330c0ccf0330f30c3c030330cccc3000cc
noncomputable def c277tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c040301c0c07000133333cccc000073001
noncomputable def c277tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199884) c277tlrl c277tlrr
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d300f7c03d0c0f4003d0cc0733013cc07003d
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c8c0320c0c8333dc0cf4c33df0cf7333d
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c277trll c277trlr
noncomputable def c277trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033333cbccf20f3c80cf2303cbc0f20c3cb0cf2
noncomputable def c277trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cff003f00cffccf3303cfc0f3333cc003f
noncomputable def c277trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c277trrl c277trrr
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrl.values = true := by
  decide +kernel
theorem c277tlrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlrr.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199884) c277tlrl c277tlrr (by decide +kernel) c277tlrl_closed c277tlrr_closed
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trrl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrl.values = true := by
  decide +kernel
theorem c277trrr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trrr.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c277trrl c277trrr (by decide +kernel) c277trrl_closed c277trrr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 18689889287
noncomputable def c278tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c303c0c00c30330c00030300c0000003000cc000c0c0
noncomputable def c278tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3f300300ccc0303cc0c3300ccc0f33033cc0
noncomputable def c278tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3264) c278tlll c278tllr
noncomputable def c278tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccc3330ccccf333330cc30333c0cc0c3300ccc
noncomputable def c278tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3301c0c04c301f0c04f001000070001cc0040301
noncomputable def c278tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c278tlrl c278tlrr
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c278tll c278tlr
noncomputable def c278trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033dcc0f4f03d00cf4c03d3cc04003dc00f7c03d
noncomputable def c278trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f2300cbc032003c8f33df0cf4333dcccf40032
noncomputable def c278trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c278trll c278trlr
noncomputable def c278trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3300cc3033cc0ccccf2f03c80cf2c33cbccf2
noncomputable def c278trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f300fc033fc0cff3cf3cc3ccccf30f3cf003f
noncomputable def c278trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c278trrl c278trrr
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c278t⟩
theorem c278tlll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlll.values = true := by
  decide +kernel
theorem c278tllr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tllr.values = true := by
  decide +kernel
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3264) c278tlll c278tllr (by decide +kernel) c278tlll_closed c278tllr_closed
theorem c278tlrl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlrl.values = true := by
  decide +kernel
theorem c278tlrr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlrr.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c278tlrl c278tlrr (by decide +kernel) c278tlrl_closed c278tlrr_closed
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trll.values = true := by
  decide +kernel
theorem c278trlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trlr.values = true := by
  decide +kernel
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c278trll c278trlr (by decide +kernel) c278trll_closed c278trlr_closed
theorem c278trrl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trrl.values = true := by
  decide +kernel
theorem c278trrr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trrr.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c278trrl c278trrr (by decide +kernel) c278trrl_closed c278trrr_closed
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 21249889287
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc00c30330c00330000c0000003000cc000c0c0
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300130330cccc00004330ccf300300ccc033330c
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200cf4c33dcccf4c03d0cc073301000f7303d
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033f303ccccf3c00fcccf2003c8c0f2033c8c033
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
