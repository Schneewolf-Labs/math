import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3189M : Machine 4 := unpackMachine4 1039460677
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c0c3c
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc32f038ffd33f7cfd0ff7ffd
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 2447364677
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cff0ffcfff3cfc00c0c3c33f03fc
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0ef0c8cf2f3c8cce
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 5007364677
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cff0ffcfff0cfcf3f30f000c00f030f03fc
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00ff038ccef33bc3233cbff1cfc4ff100cbcf2
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 11407364677
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c0c3c03f3cfc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0ef0c8cf2f3cbc0e
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 12687364677
noncomputable def c3193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc3cf0cfc00c03f030f3cfc
noncomputable def c3193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e3fcbff2f038cf2f0cbf3203cbcf2
noncomputable def c3193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3193tll c3193tlr
noncomputable def c3193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333c0ccc33f0cffce333bcce3f38033
noncomputable def c3193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0c3f30fc33c00ffccf0f3cfcf00f
noncomputable def c3193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3193trl c3193trr
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3193t⟩
theorem c3193tll_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tll.values = true := by
  decide +kernel
theorem c3193tlr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tlr.values = true := by
  decide +kernel
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3193tll c3193tlr (by decide +kernel) c3193tll_closed c3193tlr_closed
theorem c3193trl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193trl.values = true := by
  decide +kernel
theorem c3193trr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193trr.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3193trl c3193trr (by decide +kernel) c3193trl_closed c3193trr_closed
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 17807364677
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c43fccff0ffcc3f0cfc00c0c3c03f3cfc
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033f3c8c0e30cbc3233cbc0e
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 19087364677
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1f0c8ffcfff00f1f3f03fc00c0c3c33f33fc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cc03fc338ccef3cbc0e033bcce
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 22927364677
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c0c3cf0f3cfc
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfcf2f3c7c3233cbc0e
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 24207364677
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec0cfc0e33cbcf233380f13ff3ffcf3f003030f0cfc0ff3c32
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 25487364677
noncomputable def c3198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef3c83f2f0c80f10fc4cf23ff3cfc0ff0c3c00c03f033f3ffc
noncomputable def c3198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff3ffcc0fff3cf03333ccfcef3383ceff383f3
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3198t⟩
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tl.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tr.values = true := by
  decide +kernel
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 5071364677
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cfcf3f30f000c00f030f00f1
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf003c3cfcf3f03333cc0cef0cbc0ec33bcf3
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 11471364677
noncomputable def c3200tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc3ff3ffc3cf00fc00c00f030f0cfc
noncomputable def c3200tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3bff2303bc0e3ccbf3230cbc320ccbcf2
noncomputable def c3200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3200tll c3200tlr
noncomputable def c3200trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf3c0cf333fc3bcceff380f3
noncomputable def c3200trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f30f3fcfff3c03f0cf
noncomputable def c3200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3200trl c3200trr
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3200t⟩
theorem c3200tll_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tll.values = true := by
  decide +kernel
theorem c3200tlr_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tlr.values = true := by
  decide +kernel
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3200tll c3200tlr (by decide +kernel) c3200tll_closed c3200tlr_closed
theorem c3200trl_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200trl.values = true := by
  decide +kernel
theorem c3200trr_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200trr.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3200trl c3200trr (by decide +kernel) c3200trl_closed c3200trr_closed
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 15311364677
noncomputable def c3201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffc0f1f0c8cfc00c0c3cf3f3c0e
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3201t⟩
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  decide +kernel
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 24271364677
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc83f23fc8cf20fc7c32f3cbffc0ff0ffc33f00300fc0c3cf3f00f1
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff33cffcec0cc3ce333bcce3f3bcf3
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 216996677
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc32f03bc0d3fc7ff13034032
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 536996677
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000fc3200c8c32303800d03c43f103f003003c0c3c33f0c0d
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 1176996677
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37c320fc4c0d0c343fc3ff0c3c00c03f033f00f1
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f3c0cc0f3c3cfcce3f3bc0e0fc8ff2333bfce
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 1305036677
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc32f0380f100c0c3c33f0c0d
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 3865036677
noncomputable def c3207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e003cc0d00cbc3233f00f100c00f030f03f1
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  decide +kernel
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 7705036677
noncomputable def c3208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc32f0380f100c0c3c33f0c0d
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3208t⟩
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  decide +kernel
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 10265036677
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e003cc0d00cbc3233f00f100c00f030f03f1
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 15385036677
noncomputable def c3210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0cbc0ef034ccdf33403f
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3210t⟩
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tl.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 20505036677
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0df0cbc0e33f00f100c00f030f03f1
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 21785036677
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc32f0380f100c0c3c33f0c0d
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 23065036677
noncomputable def c3213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340f10fc4c0d3cf0cfc00c03f030f0ffc
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc3bcceff3bff2fcc80f2f3cbc0e
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tl.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 7705116677
noncomputable def c3214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ff0ef33bcf2f0cbf32f038c3d3ff00f13cf00300cc0c3c33f0f3d
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3214t⟩
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  decide +kernel
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 10265116677
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff0ef33bcf2f0c8332fccbc0e
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 14105116677
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc32f0380f100c0c3c33f0c3d
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 15385116677
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc32f0380f100c0c3c33f0c3d
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 20505116677
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff00f10fc4f3c00c03f030f0cfc
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bff2f0cbf32f3cbc0e
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 21785116677
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f7c32f0380f100c0c3c33f03f1
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 23065116677
noncomputable def c3220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf40f10fc4c3d3cf0cfc00c03f030f0ffc
noncomputable def c3220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3bcceff3bff2fccbcf20fcbc0e
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tl.values = true := by
  decide +kernel
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tr.values = true := by
  decide +kernel
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 28164677
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038032f0c800e33f00f100c00f030f03f1
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 2591428677
noncomputable def c3222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c330300c3c00cf0
noncomputable def c3222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31300c4033130cc40cfccffc0303c0c3f03cfc
noncomputable def c3222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c3222tll c3222tlr
noncomputable def c3222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333203f34cfcd3c0c803cd003c403f130334c3cd
noncomputable def c3222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3fc38300f0303cf30e0fcc8f00e0cc383f0e
noncomputable def c3222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3222trl c3222trr
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3222t⟩
theorem c3222tll_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tll.values = true := by
  decide +kernel
theorem c3222tlr_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tlr.values = true := by
  decide +kernel
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c3222tll c3222tlr (by decide +kernel) c3222tll_closed c3222tlr_closed
theorem c3222trl_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222trl.values = true := by
  decide +kernel
theorem c3222trr_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222trr.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3222trl c3222trr (by decide +kernel) c3222trl_closed c3222trr_closed
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 2591508677
noncomputable def c3223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0cf38300f0cfc8c0fd3c0c8f00e003c40ffc300c4303c000c330300c3f003f1
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3223t⟩
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 2) c3223t.values = true := by
  decide +kernel
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 3871428677
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3032f0c83f13ff00f10f34c3c3cf0cf000c00f03fc0cfc
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ffc3bcceff3b3f2ffcb0f2cccbf32f3cbc0e
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 3871508677
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03c43f13fc0c3c00c0cf00fc0cfc
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff33bfce303f3f2f0cb0f20fcbc0e
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 5343364677
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303fc323fc7ff100cbc0e
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 5663364677
noncomputable def c3227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f003003fc0ef0c8c0e000c03203c43f103f003003c0c3c33f0c32
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3227t⟩
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  decide +kernel
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 6303364677
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20fc7c3233c83fc3ff0c3c00c03f033f00f1
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf0f0fcf3f3303f03303ccfce333bcceff3b0f3
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 7711364677
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0c8c0ef038cfc03c4c3c00c003c03f0c32
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 8991388677
noncomputable def c3230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e303c00d00cbc3233f00f100c00f030f03f1
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  decide +kernel
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 8991428677
noncomputable def c3231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e303c00d00cbc3233f00f100c00f030f03f1
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3231t⟩
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  decide +kernel
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 8991508677
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc403d3cf0cfc00c03f030f0ffc
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ff33bfce303fc0e03cbcf2ffcbf0e
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 10335364677
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e000c0f100c0c3c33f3c32
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 10463364677
noncomputable def c3234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ff0c800ef0380f10fc4c3c00c00f033f0032
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3234t⟩
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  decide +kernel
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 10527364677
noncomputable def c3235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e000c0f100c0c3c33f3c32
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3235t⟩
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  decide +kernel
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 10655364677
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e000c0f100c0c3c33f3c32
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 10783364677
noncomputable def c3237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0ff0c800ef0380f10fc4c3c00c00f033f0032
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  decide +kernel
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 10847364677
noncomputable def c3238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e000c0f100c0c3c33f3c32
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3238t⟩
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  decide +kernel
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 11103364677
noncomputable def c3239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c033003cc0ef0c800ef03803203c43f103f003003c0c3c33f0c32
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3239t⟩
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  decide +kernel
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 11167364677
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f100c8cfc00c00f030f3cfc
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc33303bc0e00cfc33
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 11295364677
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303fc32003bc0e33f00f100c00f030f03f1
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 11359364677
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0e00cc0f100c0c3c33f3c32
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 11423364677
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffce00ccc0ff03bf0ef3cbff2003bcce
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 11487364677
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303fc0e00cc0f303c7c3200c0c3c33f000e
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 11743364677
noncomputable def c3245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cbc0e000c0f10fc4c3c00c00f033f0032
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3245t⟩
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  decide +kernel
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 11935364677
noncomputable def c3246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff038003003c0f100c0c3c33f3c32
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3246t⟩
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  decide +kernel
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 12063364677
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cbc0e000c0f10fc4c3c00c00f033f0032
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 12575364677
noncomputable def c3248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc32f03803333f00f100c00f030f03f1
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3248t⟩
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  decide +kernel
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 12639364677
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff038033003c0f100c0c3c33f3c32
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 12703364677
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c033003cc0ffc3bccef3cbff2f03bfce
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 14111516677
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc32f038c3f33f00f100c3c3030f0cfd
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 15391436677
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc0e3337ccdf0c8c3f
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 15391508677
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f13c3f433f1fc0c400f13cfc4f0fcfc3f0303c000c3f0300c3f0f031
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3fffcfc0f3f3c0fff03f0fcfcf3cefcf3bf00e3c0c8f00e0cf38303f
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 15391516677
noncomputable def c3254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff0cbc0ef0fccfdf0c40f133f0030f0c0c3cf3f3cfd
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3254t⟩
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  decide +kernel
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 18463364677
noncomputable def c3255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc0300fc003303bc0e300fc320fc403233f003003c0c3c03c400e
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3255t⟩
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  decide +kernel
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 19103364677
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0e03cbc32fccbcf203c4cfc3ff0c3c00c03f03cf03f1
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3fffcfcf33fccc3ffccfc330cccfcef3383ceff38cf3
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 20511364677
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff0c8c0ef038cfc03c4c3c00c00f003f03f1
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 21791428677
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcce30ffc0e0ccbf32f3cbf0e
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 21791508677
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10fc40fd3cf0cfc00c03f030f0ffc
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff33bfce30ffc0ef3c83f2ffcbf0e
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 23135364677
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330ffc32f0380ce33f00f100c00f030f03f1
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 23199364677
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0380ce0c0c0f100c0c3c33f3c32
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 23263364677
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce0c0cc3ffc380ce0fcbff2f03bcce
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 23327364677
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcbff203cbc32fccbcf203c4cfc3ff0c3c00c03f03cf03f1
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33f00fcc3f3cfc303030fccefc380ceff383c3
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 23455364677
noncomputable def c3264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fc0cef03bf0ef33bf3203c7c3233f003030f0f3c3ff3cf2
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3264t⟩
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  decide +kernel
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 23583364677
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff33830330fff0efccbcf2f0380ce
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 23647364677
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc80f1f0c8cfc00c0c3c3cf0ffc
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330ffccef03bf0e0338003
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 23839364677
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c320fc4ff103c4ffcfff0cf133f0f3cfcf0c3c00c03f0f0f3cfc
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fffce0ccfc3f333bf0e033bff203cbcf2f03bcce
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 23903364677
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf233cbc3203c43f1fcc8cfc0ff0c3c00c03f03cf0ffc
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc3333f3bfce30fc0ce333bc0e3fcbff2fc3bcce
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 23967364677
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0effcbc0e03cbc32fccbcf203c4cfc3ff0c3c00c03f03cf03f1
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcc33333ccfce333bcceff38c3f
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 24095364677
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4f3c00c00f030f0cfc
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc0cef3cbc0efc3bcce
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 24159364677
noncomputable def c3271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fc0cef03bf0ef33bf3203c7c3233f003030f0f3c3ff3cf2
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3271t⟩
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  decide +kernel
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 24223364677
noncomputable def c3272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce0cccc3ffc380cef3cbff2f03bcce
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  decide +kernel
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 24287364677
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf233f0ffc00c0c3c3cf00f1
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03cc3f330fffcefc380cef338333
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 24543364677
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf20fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff0c0c3c330ffcce0f3bf0effcbc0e033bfce
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 24735364677
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff00f1f0c8f3c00c033030f0cfc
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cffcceffcbc0efc3bfce
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 24863364677
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3ffc3bccef3cbff2f03bfce
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 25375364677
noncomputable def c3277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceffcbc0efc3bfce
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3277t⟩
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 25439364677
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3203c43f1f0c8cfc00c0c3c3cf0ffc
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fccc3f3cffcceffcbc0efc3bfce
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 25503364677
noncomputable def c3279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c3279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f330fcf3ffc3bcce0fcbff2f03bfce
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3279t⟩
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  decide +kernel
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 1317836677
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 2597836677
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff0fbccdf0c830fc3c7cfc03c4c3c00c3c3033f0ccd
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 7717836677
noncomputable def c3282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c3282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc03c7cfcfcf00fc33f0ffc
noncomputable def c3282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3282tll c3282tlr
noncomputable def c3282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbf32f3cbc323f37fcd30c8f32
noncomputable def c3282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fcfef0f8f3efcfbffe
noncomputable def c3282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3282trl c3282trr
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282tll_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tll.values = true := by
  decide +kernel
theorem c3282tlr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tlr.values = true := by
  decide +kernel
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3282tll c3282tlr (by decide +kernel) c3282tll_closed c3282tlr_closed
theorem c3282trl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trl.values = true := by
  decide +kernel
theorem c3282trr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trr.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3282trl c3282trr (by decide +kernel) c3282trl_closed c3282trr_closed
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 15397836677
noncomputable def c3283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc323337ccdf0f8cf1f3f00f1f0f0030f0c0c3c33f3cf1
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  decide +kernel
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 16677836677
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcfe0cfcf3ff3cbc3ef337c3233c8cfe
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 20517836677
noncomputable def c3285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c3285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfcfcf00fc33f0ffc
noncomputable def c3285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3285tll c3285tlr
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3ef3cbff2f0cbccd3f37fcdfccbc3e
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3285t⟩
theorem c3285tll_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tll.values = true := by
  decide +kernel
theorem c3285tlr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tlr.values = true := by
  decide +kernel
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3285tll c3285tlr (by decide +kernel) c3285tll_closed c3285tlr_closed
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 23077836677
noncomputable def c3286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3cf000c3c30fcc03f0
noncomputable def c3286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffcfcf0cfcf3f3ffc
noncomputable def c3286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3286tll c3286tlr
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe03f8cfefffbc3ef3cbff2fcc8fcdff37c3203cbf3e
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3286t⟩
theorem c3286tll_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tll.values = true := by
  decide +kernel
theorem c3286tlr_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tlr.values = true := by
  decide +kernel
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3286tll c3286tlr (by decide +kernel) c3286tll_closed c3286tlr_closed
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 1317916677
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c3c3030f30fc
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc3ef3f7c3230f83cf
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 3877916677
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4cfc00c3c3030f3cfc
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0cbc3e03f83cf
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 7717916677
noncomputable def c3289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c3289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fcfcf0cfcf3f0ffc
noncomputable def c3289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3289tll c3289tlr
noncomputable def c3289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf323ff7ffdf0c8cf2
noncomputable def c3289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c3289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3289trl c3289trr
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3289t⟩
theorem c3289tll_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tll.values = true := by
  decide +kernel
theorem c3289tlr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tlr.values = true := by
  decide +kernel
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3289tll c3289tlr (by decide +kernel) c3289tll_closed c3289tlr_closed
theorem c3289trl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289trl.values = true := by
  decide +kernel
theorem c3289trr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289trr.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3289trl c3289trr (by decide +kernel) c3289trl_closed c3289trr_closed
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 14117916677
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 15397916677
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef3f7c320fffcfc03c4c3c00c3c3033f0cfd
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 16677916677
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0cbc3ef3f8cfdf3f00f1f0f0030f0c0c3c33f3cfd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 20517916677
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc30f3c3c00c3c300fc0cfc
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfe33f7cfdf0cbcfe
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 23077916677
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c3c300fc0cfc
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0fbcfef3f7c320fc83fe
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 3880996677
noncomputable def c3295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c3295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cbc32f0f8ccdcfc4ff1ffc7ccd
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3295t⟩
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  decide +kernel
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 10280996677
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30fbc3e30c8ccdf337c32f0c4cfcf3f0c3c00c3c3003f00f1
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 20520996677
noncomputable def c3297tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5ef56b9b8000050756b9b8000055f56b9b800005000076a400000000001802b6a500000180000050000048c0000502d6b9b8
noncomputable def c3297tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa902fab9d8000ad0016b9d8000a9003ab9d8000055ad6b4cc000005ad6b9c000000ead6b9c00000502d6b4cc00005ead6b4cc
noncomputable def c3297tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23867133311424) c3297tllll c3297tlllr
noncomputable def c3297tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x153b5ad7d9e00153b0017d9e00153b02d7d9e0000a9ef7ab9d8000a9eafab9d8000a9077ab9d8000a95f7ab9d80153b0001d9e0
noncomputable def c3297tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x153b077bd9e00153b5afbd9e00153beafbd9e00153b003bd9e00153b0757d9e00153b5f57d9e00153bef57d9e00153b02fbd9e0
noncomputable def c3297tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23347087268320) c3297tllrl c3297tllrr
noncomputable def c3297tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 727375854040) c3297tlll c3297tllr
noncomputable def c3297tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x507573725000005ad7381500000ead73815000005ad732810153bef7bd9e0015b5000002810000000003281015b500003815
noncomputable def c3297tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x153b5f56bc2d0153bead6bc2d0153b0756bc2d0153b02d6bc2d00005ef5737250153b0000bc2d0153b0016bc2d0153b5ad6bc2d
noncomputable def c3297tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23074387749) c3297tlrll c3297tlrlr
noncomputable def c3297tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xa9ef7b3b6d000a9077b3b6d000a95f7b3b6d000a95afb3b6d000a9003b3b6d000a902fb3b6d000a9eafb3b6d0000502d737350153b5f7abc2d0153bef7abc2d0153beafabc2d0153b003abc2d0153b02fabc2d0153b5afabc2d0153b077abc2d000ad00173b55
noncomputable def c3297tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23347162692653) c3297tlrl c3297tlrr
noncomputable def c3297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23344749205984) c3297tll c3297tlr
noncomputable def c3297trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa9ef56bdae000a90756bdae000a95f56bdae000a95ad6bdae000ad00000a9e000a90016bdae000a902d6bdae000a9ead6bdae
noncomputable def c3297trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a7785f56beaf2a778ead6beaf2a7780756beaf2a77802d6beaf2a77800000eaf2a7780000beaf2a7780016beaf2a7785ad6beaf
noncomputable def c3297trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 763816983922063) c3297trlll c3297trllr
noncomputable def c3297trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a7780001deaf2a7785f7abeaf2a778ef7abeaf2a778eafabeaf2a778003abeaf2a77802fabeaf2a7785afabeaf2a778077abeaf
noncomputable def c3297trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a77802fbdeaf2a778ef57deaf2a778003bdeaf2a7780757deaf2a77802d7deaf2a7785ad7deaf2a778ead7deaf2a7785f57deaf
noncomputable def c3297trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 747083792899759) c3297trlrl c3297trlrr
noncomputable def c3297trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 747087806774959) c3297trll c3297trlr
noncomputable def c3297trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x105ad6b5cf000ae0016b5cf0001002d6b5cf2a778ef7bdeaf2a778eafbdeaf2a778077bdeaf2a7785f7bdeaf015b60000b5cf
noncomputable def c3297trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xae077ab5cf000ae5afab5cf000aeeafab5cf000ae003ab5cf000100756b5cf000105f56b5cf00010ef56b5cf000ae02fab5cf
noncomputable def c3297trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 72659416527) c3297trrll c3297trrlr
noncomputable def c3297trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1536ef7bd5cf01536077bd5cf015365f7bd5cf015365afbd5cf01536003bd5cf0153602fbd5cf01536eafbd5cf015365f57d5cf01536ead7d5cf015360757d5cf0153602d7d5cf000aeef7ab5cf015360001d5cf015360017d5cf015365ad7d5cf01536ef57d5cf
noncomputable def c3297trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 748926186959) c3297trrl c3297trrr
noncomputable def c3297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 747085317791407) c3297trl c3297trr
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 725849473922) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 4 5 0xef7bd5f7bd077bdeafbd5afbd02fbd003bdef57d5f57d0757dead7d5ad7d02d7d0017d0001def7ab5f7ab077abeafab5afab02fab003abef56b5f56b0756bead6b5ad6b02d6b0016b0000b00000), (unpackWindows 6 4 5 0x153b015b5000ad000a90000500000), c3297t⟩
theorem c3297tllll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tllll.values = true := by
  decide +kernel
theorem c3297tlllr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlllr.values = true := by
  decide +kernel
theorem c3297tlll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23867133311424) c3297tllll c3297tlllr (by decide +kernel) c3297tllll_closed c3297tlllr_closed
theorem c3297tllrl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tllrl.values = true := by
  decide +kernel
theorem c3297tllrr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tllrr.values = true := by
  decide +kernel
theorem c3297tllr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23347087268320) c3297tllrl c3297tllrr (by decide +kernel) c3297tllrl_closed c3297tllrr_closed
theorem c3297tll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 727375854040) c3297tlll c3297tllr (by decide +kernel) c3297tlll_closed c3297tllr_closed
theorem c3297tlrll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlrll.values = true := by
  decide +kernel
theorem c3297tlrlr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlrlr.values = true := by
  decide +kernel
theorem c3297tlrl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23074387749) c3297tlrll c3297tlrlr (by decide +kernel) c3297tlrll_closed c3297tlrlr_closed
theorem c3297tlrr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlrr.values = true := by
  decide +kernel
theorem c3297tlr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23347162692653) c3297tlrl c3297tlrr (by decide +kernel) c3297tlrl_closed c3297tlrr_closed
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23344749205984) c3297tll c3297tlr (by decide +kernel) c3297tll_closed c3297tlr_closed
theorem c3297trlll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trlll.values = true := by
  decide +kernel
theorem c3297trllr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trllr.values = true := by
  decide +kernel
theorem c3297trll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 763816983922063) c3297trlll c3297trllr (by decide +kernel) c3297trlll_closed c3297trllr_closed
theorem c3297trlrl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trlrl.values = true := by
  decide +kernel
theorem c3297trlrr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trlrr.values = true := by
  decide +kernel
theorem c3297trlr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 747083792899759) c3297trlrl c3297trlrr (by decide +kernel) c3297trlrl_closed c3297trlrr_closed
theorem c3297trl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 747087806774959) c3297trll c3297trlr (by decide +kernel) c3297trll_closed c3297trlr_closed
theorem c3297trrll_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trrll.values = true := by
  decide +kernel
theorem c3297trrlr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trrlr.values = true := by
  decide +kernel
theorem c3297trrl_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 72659416527) c3297trrll c3297trrlr (by decide +kernel) c3297trrll_closed c3297trrlr_closed
theorem c3297trrr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trrr.values = true := by
  decide +kernel
theorem c3297trr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 748926186959) c3297trrl c3297trrr (by decide +kernel) c3297trrl_closed c3297trrr_closed
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 747085317791407) c3297trl c3297trr (by decide +kernel) c3297trl_closed c3297trr_closed
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 3) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 725849473922) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 1321036677
noncomputable def c3298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c3298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c3298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3298tl c3298tr
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3298t⟩
theorem c3298tl_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tl.values = true := by
  decide +kernel
theorem c3298tr_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tr.values = true := by
  decide +kernel
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3298tl c3298tr (by decide +kernel) c3298tl_closed c3298tr_closed
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 2601036677
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc3ef337c320c3f0f1f0c40f133f0030f0c0c3cf3f0ccd
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 3881036677
noncomputable def c3300tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a6e01d55b4002d6bb725000a3aedcd40006ebb2812b6e0000a0400000032812b6e000e054054d6b5de0015a01d77800548eb5de0000a001da9000000001806dca0000600002800048c00015dd7720002d7754ec
noncomputable def c3300tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x568070c5f01523aab17c054d6aac5f01535aeef58adc0003ac201523aeef58000576e91700243aeeae8a9c0eb5aaa2a715ad6aa80568000b9e2a6f5ad55b405480003822a7001d6aa800956bbaba
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728951903597) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xad763aeebbad6b51d6a01d40018000), (unpackWindows 5 3 5 0x15b7015a02a40028000), c3300t⟩
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tl.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tr.values = true := by
  decide +kernel
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728951903597) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 7721036677
noncomputable def c3301tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c3301tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1f3c7ff1fff3c3133f3cfc3ff3f31
noncomputable def c3301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3301tll c3301tlr
noncomputable def c3301trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8f32fccbcf2ff34c323337ccd3f37c32
noncomputable def c3301trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff3fbffef0f8f3efcf8c0f
noncomputable def c3301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3301trl c3301trr
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3301t⟩
theorem c3301tll_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tll.values = true := by
  decide +kernel
theorem c3301tlr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tlr.values = true := by
  decide +kernel
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3301tll c3301tlr (by decide +kernel) c3301tll_closed c3301tlr_closed
theorem c3301trl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301trl.values = true := by
  decide +kernel
theorem c3301trr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301trr.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3301trl c3301trr (by decide +kernel) c3301trl_closed c3301trr_closed
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 10281036677
noncomputable def c3302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1f0c4f313ff3ffc30c7f31
noncomputable def c3302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3302tll c3302tlr
noncomputable def c3302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf23f37fcdfc34ccdf334032
noncomputable def c3302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff3fbffe30fbc3efcf8c0f
noncomputable def c3302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3302trl c3302trr
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3302t⟩
theorem c3302tll_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tll.values = true := by
  decide +kernel
theorem c3302tlr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tlr.values = true := by
  decide +kernel
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3302tll c3302tlr (by decide +kernel) c3302tll_closed c3302tlr_closed
theorem c3302trl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trl.values = true := by
  decide +kernel
theorem c3302trr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trr.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3302trl c3302trr (by decide +kernel) c3302trl_closed c3302trr_closed
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 15401036677
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcf0c7c3c00c3c3030f0cfc
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc32f3c4ccdf337c3e
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 16681036677
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034ccdfff3c3103c7cfc0ff0c3c00c3c3033f0ffc
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0f8cfef0c8cf2f3cbcfe
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 20521036677
noncomputable def c3305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c3305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3305tll c3305tlr
noncomputable def c3305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbf32f3cbff23f37fcdfc34ccdf337c32
noncomputable def c3305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe3cfbf3ef3f8c3f
noncomputable def c3305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3305trl c3305trr
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3305t⟩
theorem c3305tll_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tll.values = true := by
  decide +kernel
theorem c3305tlr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tlr.values = true := by
  decide +kernel
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3305tll c3305tlr (by decide +kernel) c3305tll_closed c3305tlr_closed
theorem c3305trl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trl.values = true := by
  decide +kernel
theorem c3305trr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trr.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3305trl c3305trr (by decide +kernel) c3305trl_closed c3305trr_closed
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 21801036677
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aea01bb574002bb5762d000bad5d8b4aba80037150000000ca040005d91281000a375d8b4002eaf35e4000babb3310002baf35e4000a001d69000000001805d4a0000600002800048c000aebb3310aba8000281
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x157ad6af5c0558ddabd70156ed6af5c0006aec8970157ad5eb380003aec897015601baf5c0558dd7ace0172ed5e6c805ceb579b201560002a78ababb5ad5d2aebad6b57405480003820172375e6c8055bb57ace
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737272507741) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ad69dad0ddad6aeed5c6eb806ed5d8ebb00018000), (unpackWindows 4 3 5 0x2aea02ac0028000), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 2) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737272507741) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
