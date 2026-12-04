import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c191M : Machine 4 := unpackMachine4 21735065217
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd30373c13f04ccdc304c0103073f000c03f03fc03c1
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffcfcf0f30fccff300cc3fecff80fe00fb03ec3f80f3
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 21735073217
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c0103073f000c0cf00fc0ff0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b3cd3f34ccdcf04fc130343cd
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf3fe03fb0fe0ff8033
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f0fcf3f33fcc0ff
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 21735097217
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cc04c010c04f0100073f03fc30f000c00f00fc3001
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccdcc34f0d0f3700d3034fc10f073c1003430d
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec3f833e00fb03eccfb0c20f0b302c008302030b3c2
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc33f3fcc03f03ff0f30fcc333cff803303cf3f3
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 21735105217
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c13304ff000c03f0cfc0c01
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08fcdc0083cd3f04c0d33373cd
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fec3f833e3c0803ec0fb33e
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcff30ffc3f300cc0f3c3cf3f3
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 21735113217
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30b3c23f37002cc08ccd0f34c0dcf04fc13c373cd
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f300cc333cccf0fe0ffb33ec0f833e03fb3fe
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3f333cc3f33fcc33f
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 21735177217
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdc3f4cfd30f73c13f040fdc304c0103073f000c03f03fc03c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3fcc3ff0fcc0f3c3cf3f3cffb0fe0ff803e3ff700203f8033
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 21735185217
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c304ff000c03f0cfc0c01
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ffdc0083fd3f04c3d33f73fd
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c197tll c197tlr
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303fc0f3cff8033c3f8fc200f80fe0ffb0f3
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 21735193217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd30f73c13f04cfdc304c0103073f000c03f03fc03c1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3fcc3f3cfcc0ff03cf3fe00cf0fe00f80fe0ffb0f3
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 24295041217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0f0b3c23f0b0c100c0c010307002
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3f303cf0f30fccff3
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 615369297
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033700200f8c0100c0c3000300c1
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1063369297
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c0103070c103c30f000c303030c000c
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03e03fb0fec3370023f04c0d033403e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1191369297
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10c30730c1003043001cc00700c100033033030cc33030000c0303000cc3000c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0cf8c33e300fb00c2000f8033e3000b00cd303373cc1333043cc10033400c2
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1255369297
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcf00200f803330040c100c0c3000300cd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 423369397
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033700200f8c0100c0c3000300c1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 551369397
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc002c00803e30040c100c0c3000300cd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 615369397
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033700200f8c0100c0c3000300c1
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 871369397
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002300803e30040c100c0c3000300cd
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1063369397
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c30f033c333000c303030c0f30
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c10330c013c070c1
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec00b302c3083cd3c340cdc3373cd
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0330ccf0fe0cfb33e03f8033
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1191369397
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f30c3c033000c303030c3330
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cc13f040c1cc30c013c070c1
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c209tll c209tlr
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc033c0cc0fe0cfb33ec3f803ec308cc2cc080cdc337002030b03e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1255369397
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcf00200f803330040c100c0c3000300cd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 423369597
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30433c3004f01ccc0f3000c0c300cc003c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f03e0cfb33ecc0b0c203370cdc00803e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 551369597
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc103340c13004f01c30403cc0f0c3000c30303cc033c
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc30cfb33e030f0c200fb302c0083023c0b03e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 615369597
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400cd0c0043c010cc04003c030f03c30000c030300ccc0033c
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c0cc30000c0c0300c0cccc2000f8c30230008cc02303080c3e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1063369597
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3fc003cc0f03f000c303030c33f0
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c10ff33fc30070c1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f3700200f83cd03370cd33373cd
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3f83fecffb0f3
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1191369597
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f30f0cfc003c0cc333000c303030c0f30
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370c13304fc13004f01ccf30fccff00c1
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0c20f0b3c23f3700203370cd3337302
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f3c3cccf3c3f83fec0f833eccfb3fe
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1255369597
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf00200f80f330040c100c0c3000f00cd
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 5671393217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f00200f800303040cd00c0c303004002
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 6311393217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccc1033070cc10c30400c1c030730c10c007033030cc33030000c0303000cc33001
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f000cc000fc0cf8c03e00cf8c33ec0308c0020030b00cdcf30400cd30334003e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 10279393217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000b00200f80c100c0c3030040cd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 11943393217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc00803e000c0c100c0c3030040cd
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 12071393217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f00200f800303040cd00c0c303004002
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 12583393217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3400cd00f34330d00f04300d0fc3430010cfc03ff00c3c000300c0c000f0033c000c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c000f30fcccff30033cc0f300ccc0f33000cc003e003f80cfe300ccccf3
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 16679393357
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf803f000b0023008c01030400c00c0c3000040cd
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 16679393577
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c0733c30040c1c0f0f3000f033000c0c30ccc033c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0cf803ec0fb33ec308f020308c02c337002cc08cc2
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 20583393217
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fb0fec00f00230340cdc33403e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 21095393217
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c03f03fb00200fb00330340c10f040f000c0c3030040cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 21223393217
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03fb0fec0cf00230340cdc33403e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 21415393217
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337fc130340cd0f073c130040c1c304fc1
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff803e03fb0fe3f37fcdf3343cdcf37002
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fc0ccc33f0cf03f
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 21735393217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34c0d03043c103343f03fc00f000c0c3033c0c01
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff03333cc0fec00803e0ff803f
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 23079393217
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10334f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33eccf803fc30803ec00b302030b03e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 24743393217
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10334f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff33e030f0c300fb03ec00b302c30833e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 24871393217
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334c0020cc0400c10033433300c0040c30000c030300f0c03c01
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00cfc00c30330c003f33308003e00c08c302303080c3e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 39409217
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f01030733000c0c300cc0f30
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb30203370cdc00b0c2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 39425217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c010cc043c30000c03030030c03330
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3e30308ccc2000f8030203334c00233008c302
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 5223433217
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c00f03fb00200f800330340c10f040f000c0c3030040cd
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 7783433217
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303003c03e033700203f80c10f040f000c0c303004c0d
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 10343433217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c00f00f8002c0080fe30340c10f040f000c0c3030040cd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 18023433217
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130343c1c304cc1cf070f03004c3000c303003c00c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0c0f3033c0c0fec3f803ec337002c0f8c03
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 20583433217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30300fc03e033700203f80c10f040f000c0c303004c0d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 167433217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f00200f80c100c0c3030040cd
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 231433217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10334f0103070c1ccc0f3000c0c300cc0c01
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c33eccf8303c30803ec00b302030b03e
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1575433217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c303007002
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 7975433217
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03e0c0c0c303040cd00c0c303007002
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10535433217
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003f00200f830303040cd00c0c303004002
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 14375433217
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03e0c0c0c303040cd00c0c303007002
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 20775433217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c03f03fb00200f830330340c10f040f000c0c3030040cd
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 23335433217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdc008cc103070c10334f30300433000c0c30ccc0f01
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0c3cc0cf03c30c33eccf803e030b0c2c0f8303
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 423433217
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10c0043c010cc043c30000c03030030c03330
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333308003e030f8c30203334c00233008c0c2
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 487433217
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc0340cd33040c1c30400d3004001c004c3000c30303cc0f01
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c003c00c3030cf803ec0fb302c008302c30b33e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 551433217
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0f0043301003043330000c030300f0c03001
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333308003e030f8c302300080c0233008c0c2
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 615433217
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333433010030400cd0ccc03001000c030300f0c03c01
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303030f800030300cccc233008c30230308003e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 743433217
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0ccc0cd0f370023fc0c0100c0c3033c00c1
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 807433217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33430c13c307f0c10c0073001000c03030cc0c000c1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf333300fbc03ef0334c002000f80333
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 871433257
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf002330803e30040c100c0c300c300cd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 871433277
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33040cd0304c013c070c1cc30f300c3033000c0c30ccc0f0c
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf33ec0f833e0ccccc2f3080c2c00b302c30803e
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 871433337
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04f0c30040c10c3000cc030c3000c30303cc330c
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf33ec0f833e0ccccc2f30b302c337002c30803e
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 871433357
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0c0c3330c3cc000c00c303030c300c
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33400dc0340cd03070c1c004c013c04cc1
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bf02c308cc20c0b302c008c02f008f02
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033c0f833eccfb033
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 871433377
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcdc304cc13c04f0c30040c10c3000cc030c3000c30303cc330c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33ccfb03e0cf8333f30b0c23308c02000b002cc0803e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 871433397
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334c002003043c010cc0400cd00c30000c030303c30000c030300ccc03001
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3300ccc0c3e0f308003e000ccc0c20c308c302330083c020cc08ccc2
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 871433437
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf833333083cdc008fc2030433c3004cf000c0c303fc00cd
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 871433457
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c307f0c1003043001cc00430c13ccf0333ccccf33030000c0303000cf3f33c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccff3330cccfc03e00ccf3333000f8f0c2fc308c00230337c0cd0c308c03e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 871433477
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf002330803e30040c100c0c300cf00cd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 871433557
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33040cd3c040c1c30733c3cf0f3000c0c300cf0c01
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf330cfb33e0ccfcc200fb0c2c00b302330b03e
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 2215433217
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3c0c010307c3000c303030c00f0
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc334fc1f3043c1cf07fc1
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0fec00803ec0fb0fe
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ff3cc00fc03c30f
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 11175433217
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf004f3300c004f0010f0c0fc30000c030303c0c03330
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002033343ccd3000800cd0cc04f3010030430cd
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64513) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ef0308ccc2f330bc3023300bcc0230c08c0c2
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3c03cfc0f00c3c30f3030f83c3e00ccc3cf3
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64513) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 23975433217
noncomputable def c266tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x962552250d482589628943520962551450d48258962514352096251a250d480042400063440962500650d480000000000c00000089f183000000227ce0c00962519450d48
noncomputable def c266tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x94618945222d25184689488b494610065222d25184651488b494615145222d00426289f6064000400635a25000000003100400007c60c40100001f383100404610001a22d
noncomputable def c266tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1138166334465) c266tlll c266tllr
noncomputable def c266tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x9625006892892589465224a24011d1a28a27d0047548a289f4011d8a28a27d10984652289f442615148a27d25186289488b401098a27d8390008401a289f442618948a27d
noncomputable def c266tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x40000090e0001227c62438425889435a95109100000180800008a27c6022589628a24a24425819435a952589625224a2496251a2892892589548a24a24425851435a95
noncomputable def c266tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165087021666953) c266tlrl c266tlrr
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163145710903853) c266tll c266tlr
noncomputable def c266trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x42585228a57e1096228a295f842515142e15e10946250b857842581a28a57e00425489f851800110062e15e00002289f384800048a27dd2600000689f851842511942e15e
noncomputable def c266trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x189525148948a6254a2522522989528a25148a6254801a2522989521948948a6254a2514522989521a25148a625480194522989521945148a625494514522989525225148a
noncomputable def c266trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432460257137802) c266trll c266trlr
noncomputable def c266trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x945752250b372515e28942cdc945751450b372515e25142cdc94571a250b370115c00062cdc945700650b376254948a2522989528a28948a00000635a444c945719450b37
noncomputable def c266trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1a289f870042548a27e1c425119489f871094545227e1c425189489f8710946250d5dac00048a289f7700044018d5dac42511943576b10945450d5dac001100689f87
noncomputable def c266trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1139522572643) c266trrl c266trrr
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 432460695901322) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 19494308110) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x228a25228868a28948945221948801a28a27e289452250689489451451419450019489f3a250d51434650d0063627c6000180000), (unpackWindows 7 3 6 0x9625109604251000440109000100000), c266t⟩
theorem c266tlll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlll.values = true := by
  decide +kernel
theorem c266tllr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tllr.values = true := by
  decide +kernel
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1138166334465) c266tlll c266tllr (by decide +kernel) c266tlll_closed c266tllr_closed
theorem c266tlrl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrl.values = true := by
  decide +kernel
theorem c266tlrr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrr.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165087021666953) c266tlrl c266tlrr (by decide +kernel) c266tlrl_closed c266tlrr_closed
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163145710903853) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trll.values = true := by
  decide +kernel
theorem c266trlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trlr.values = true := by
  decide +kernel
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432460257137802) c266trll c266trlr (by decide +kernel) c266trll_closed c266trlr_closed
theorem c266trrl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trrl.values = true := by
  decide +kernel
theorem c266trrr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trrr.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1139522572643) c266trrl c266trrr (by decide +kernel) c266trrl_closed c266trrr_closed
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432460695901322) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 19494308110) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 4903433217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0f034330d00f04330100304300d0c0043330033c00c30000c030300f0c03c01
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f00ccc000f003f8003e030f80cfe30308030230c080c0200008c00233008ccc2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 6183433217
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d0030403c10c0340cf0000c03030003c03001
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c03330003c0cfe30008003e003f80033
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8743433217
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0cc3403c10cc0400c10c0340cf00c0043c30000c030300ccc03c01
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe00cccc0c233308cc0203334c00230c08003e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 10023433217
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0f034330d00f04330100304300d0c0040cf0000043c30000c030300ccc03c01
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f8033333308c302303080c0200008c00233008003e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11303433217
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3400cd0c03400c100f043c0d0f0040cf00c0043c30000c030300ccc03301
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe00cccc0c233308cc0200008c00230c08003e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 12583433217
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf034330d00f04330100304300d0c00400f0033c03c30000c030300ccc03c01
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f000cc00fe033f80333000f8c0c233308cc0203334c00230c080c3e
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 15143433217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d0030403c10c0340cf0000c030300ccc03001
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0333000fc00fe03334c002000f80cfe
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16423433217
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3400c100f04300d033c03001000c030300ccc03301
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0cfe00ccc003f33308003e03334c0023030800fe
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 21543433217
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf034330d00f04330100304300d0c00400f0033c03c30000c030300ccc03c01
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe00cccc0c233308cc0203334c00230c08003e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 22823433217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0cc3403c10cc0400c10c0340cf00c0043c30000c030300ccc03c01
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe00cccc0c233308cc0203334c00230c08003e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 25383433217
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00403f00c0043330000c030300f0c00cf0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334330d00334300d0030403c103f043c0d
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f8ccc2000f8c3020f334c00233008c0c2
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc003f030fc00f3033f803fe00ccc0cf3
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1127433217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370c133040cd3004f0100c0c303cc00c1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccf8333cccf03ecc0b0c200f833e
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2471433217
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd30c8053048000919f7b065d1fa004480002010000000c807b0480065c84cb065d1fa004480065900000000060000051a61804c1200197225ec19747e8
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2264ba3fd8532f2e8ff619792032e147de480cb8514cba032e14532b9974d3597ae65d34d7c9800cba250112ba3646400200cba259760032e897deb9974d35
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055657089305) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x976000192b88991974eb697bcba36e9bdef2e8dba6f26000192b8002000048e0009469923a0990000302f7bcba3fd8489200003020000ba34c0932f2e8dba6
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25ef2e9ac5ff7bcba6b17d32e99746c32264ba6b17d32f2e9ac5f000065d1a4e5e499746c397bc65d12fbdef19744be2264ba36fdbde499746c3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1318313215166) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2606825537377) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcba2e8d019746980030000), (unpackWindows 14 3 5 0x3def4bde4cbc99748994bb0f261ef265e4f6094c1202240020000), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055657089305) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1318313215166) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2606825537377) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 3751433217
noncomputable def c280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c9200197225ec19705b8f7b065c16e3ae480065c8013065c16e132c19705b80000000060000051a6180011200196409ec19705b8
noncomputable def c280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c9900cba250008032e8965d700cba252264032e89532480009190000000c80400034c3201eb920002464044ae8d919
noncomputable def c280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829249) c280tlll c280tllr
noncomputable def c280tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22e0bf619792032e507de480cb9414cba032dd47deb9974d354cae65d34d49eb9974d3597ae65d34d49e480cb941
noncomputable def c280tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9ec1974769f7bcb82fd8404c19747694cb065d1da49ef2e0bf61f264b82fd8404f2e0bf614cbcb82fd865ef2e0bf61
noncomputable def c280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590874722145) c280tlrl c280tlrr
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20293569845) c280tll c280tlr
noncomputable def c280trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4cbcba36e9800251a648e0008ba36e9804f2e8dba692640000c080002e8d302f7b065d1da4892000030272640000c08002000048e
noncomputable def c280trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3def19704ae4cbc65c12b89ef19704ae97bc65c12bbc9900064ae97bcba36e9bdef2e8dba6975c00192b804f19704ae
noncomputable def c280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 682680179622) c280trll c280trlr
noncomputable def c280trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9e499746cb000065d1a4d32e99746bb011265d1b2c8992e8dbf6261c032e14a58700cb852f61c032e14bc992e8dbf6
noncomputable def c280trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3def2e9ac5f4cbcba6b17c9ef2e9ac5f97bcba6b17fc992e9ac5ff79265d1b2c0022e9ac5f2264ba6b17c04f2e9ac5f
noncomputable def c280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2603984832203) c280trrl c280trrr
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590853131958) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2605998098281) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x65d0cb82e8d019746980030000), (unpackWindows 22 3 5 0x3def4bde27bc997804f265df7b12f609ec26580131e4c88994baef7932f249e4a649eb9202240020000), c280t⟩
theorem c280tlll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlll.values = true := by
  decide +kernel
theorem c280tllr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tllr.values = true := by
  decide +kernel
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829249) c280tlll c280tllr (by decide +kernel) c280tlll_closed c280tllr_closed
theorem c280tlrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrl.values = true := by
  decide +kernel
theorem c280tlrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlrr.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590874722145) c280tlrl c280tlrr (by decide +kernel) c280tlrl_closed c280tlrr_closed
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20293569845) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trll_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trll.values = true := by
  decide +kernel
theorem c280trlr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trlr.values = true := by
  decide +kernel
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 682680179622) c280trll c280trlr (by decide +kernel) c280trll_closed c280trlr_closed
theorem c280trrl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrl.values = true := by
  decide +kernel
theorem c280trrr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trrr.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2603984832203) c280trrl c280trrr (by decide +kernel) c280trrl_closed c280trrr_closed
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590853131958) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2605998098281) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
