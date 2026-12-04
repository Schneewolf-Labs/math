import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def c191M : Machine 4 := unpackMachine4 718771297
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c307300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f33333403320f304c0cd03334030e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 718779297
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c304330103c043f010cfc03ff0000c330300c3c0300c
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03300ccc0f3300cc80c0e00f340fcd030c8030e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 718787297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c0c3030330c1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf30eccc8f320c38f0e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 718811297
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c3030330c1
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf30eccc8f320c38f0e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 718819297
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4cc1f304c3df0040c100c0c3030330c1
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0ec0cc0f3303830e0ccb3323ccb30e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 718827297
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c3030330c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30eccc8f32303b30e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 718723337
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320c380c100c000c3030cc1
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 718747357
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f300380320cc830e00340c13304c0c00c0c3030040cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 718827357
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f4cc1f30403df0040c100c0c3030330c1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf30e3c3b0333cc8c0e30c8332ccc830e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 718747377
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc332003830e0304cc100c0c3030300cd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 718827377
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbcc103f70fd03070c100c0c303030cc1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1998723397
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30e03cccc100c0c0c0304332
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8398723397
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30e03cccc100c0c0c0304332
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 21198723397
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc30e3f0433203cccc13f300c13c3003003c0c0c33303c1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 22478723397
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc30e03cccc100c0c0c0304332
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 25038723397
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc30e03cccc100c0c0c0304332
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 718747437
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334cc1f3040cd30f00c100c0c30f0c30c1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf0e00cc0f3c03830eccc8f32003b30e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 718827437
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3040fdc3f40c1c307c3000c0c3030f0cc1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0ec0cfc0e0c3bf32ccc8f32303b30e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 718747457
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0cc8cc1f3040cdf0040c100c0c3030f30c1
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e3cc800e3038f0e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 718827457
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0040c100c0c3030f30c1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30eccc8f32303b30e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 718731477
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80cd3307cc1c337c01030403c00c0c3030f30c1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0ec0cfc0e0c3bf32ccc8f32303b30e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 718739477
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c8032c0c80cdf30400dc3370c1f0040c1000403030c0c3c3004cc1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3fc3b30e3c38033f03b00e303bf32ccc8f32003830e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 718747477
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb0cdf3040cdf0c80c1c304c3c00c0c30f004cc1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cc30ecc38c0efcc800ef038f0e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 718771477
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c33c3f0f03c3ccf0f3fc3c3c0f0303ccc0f0f330000c33030fccc3f03c
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30dfcc34f00d0f307fcc1fc03400c10c307f33ccccf0f33cfc007f0c1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3c830f23cccbf332cc3c8f032fc0c8fccd0f3373ccdff3340332
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3f33cc00f3fcc3bc033f03cff00e00c3bfcf2cf3c8fcf23c038f30e
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 718779477
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cccfc03ff0cffc330f0000c330300c3c033f0
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cd0030430c1303343f010cc04f30103c04ff01
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e3c0c80c3200cc8cfcd30f37c3cd03f37cfcd
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0f3333ccc03330f038030ef00ccc333
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xf0fc300), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 718787477
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f3040cdc3340c1c304c3c00c0c30f004cc1
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830e3ccbf32303b30e
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 718811477
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f3040fdc3f40c1c304c3c00c0c30f004cc1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830e3ccbf32303b30e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 718819477
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f7c32f304c3d03f40c1c304c3c00c0c30f004cc1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0ec0cfc0e0c3bf32ccc8f32303b30e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 718827477
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f3040fdc3f40c1c304c3c00c0c30f004cc1
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccf0efc3b033f03830e3ccbf32303b30e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 718859477
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c1fc00400c1c030430fc000c330300c0f330fc
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc8f03200cc8c0fd0cf0733c13cf07c0fd
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ef0c380f0ec3c3b030ef0cc8f00e00c38c30e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc00f30fc3b3f0ef00cf00f3
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 718875477
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c833203f4cc1f3070fd0307cfcf004c3c00c0c3033f30c1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0f3c3cf3f3fc3b30e3c3bc0efcc8c0e0c3b033
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 718731497
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cc8cc1f304ccd30f00c100c3c30c0f30c1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc33f0cc0f3cc38f0e3ccbf320c3bf0e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 718739497
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3370cd333700df30400d03370c130040c130f003030c3c300004cc1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3fc3b30e3c38033c03bf32003b332c0c83323cc830e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 718747497
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0ccb0cdf3040cd33340c1c307c3000c0c3030f0cc1
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033f0cc30ecc3800e3ccbf32c038f0e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 718771497
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3030f033c
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc30e3337ccd0ccbc33
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 718779497
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x18662d4400a3273c45002939cf11400a0f0cc45a456000f094148807862d0029864f11400000032010522c9ce780148ce739e005223c3278000000001808ad20000600148800058c0523864e7800038003711
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa4e788bb002986622ec00a32788bba456000120c000330ea1e00013c3a87800a00038bb00013c58e0800000643820000cc58e08003b278759000139e2d44003e198759000f39e1d64000006ea1e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52923217) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273c3278c33001e2739b273c3263c300018000), (unpackWindows 4 3 5 0x280a469158000), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52923217) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 718787497
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc13337ccd03070c100c3c3030f0cc1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3bc3303cf30e3ccbf320c38f0e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 718811497
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f3f3f43320c380c13304c3c00c3c30f0f0cfd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 718819497
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf0f7cc130f40fdc307c010307c3000c0c3030f0cc1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0ccf0efc3bc330c38c0ef038f320ccb332fccb30e
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 718827497
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ccb0fdf3040fd33f40c1c307c3000c0c3030f0cc1
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc3b033f0cc30ecc38c0e3ccbf32f038f0e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 718723537
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30c380f33f04cc10f043323ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 718747557
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc332003830e0304cc100c0c3030f00cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 718827557
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c3030f30c1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3b03303cc30eccc8f32303b30e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1998723577
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c380ce03cccc100c0c3c0304332
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 8398723577
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c380ce03cccc100c0c3c0304332
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21198723577
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff00c13304c3c00c00f00fc0cfc
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3ce0cc830e03380f3
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 22478723577
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c380ce03cccc100c0c3c0304332
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 25038723577
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c380ce03cccc100c0c3c0304332
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1998723597
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc830e03cc0c100c003c30f0cc1
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 8398723597
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3320c380f33cf00c100c033030f0cc1
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 10958723597
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c30e03cccc100c0c3c0304332
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 14798723597
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc30e03cccc100c0c3c0304332
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21198723597
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0c38fc10cc80f33304ffc0304c3c00c03f033f03c1
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 22478723597
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3320c383f30f040c13304cfc00c0c3c3ff0fc1
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 25038723597
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30cc830e0fcc0c13304cfc00c0c3c3ff0fc1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 782731217
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320c38cc100c30300304c0d
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 782747217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f304c0dc0cb0c100c0c010304cc1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c3803303cc30e3cc800ec03b30e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 782755217
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f304c0d0ccb0c100c0c010304cc1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cf30e003b00e0c38f0e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 782811277
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7032f304c3d33f40c1c307c0c00c3c303004cc1
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f33c3bf0e00cf00e0c3bf32ccc8f32003b30e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 782811297
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4332f304c3d33f40c1c307c0c00c3c303004cc1
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cc30ecc3800e3ccbf32c038f0e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 782811477
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c833233f7cc130f7cfdc307c010307c3c00c3c303004cc1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300ccf0efc3b0330c38c0ef03800e3ccbf32c03b30e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 782811497
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33233f7cc130f7cfdc307c010307c3c00c3c303004cc1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cff0e00cfc33cc3bc0e0c3b00efcc800e3038f0e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 782827217
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230f7c320ccb0c13307c0100c0c010307cc1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cc30ecc38c0e003b00ef038f0e
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 782835217
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3230f4332cccb0c13307c0100c0c010307cc1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f300cf033f0cf30e3c3bc0ec038c0e0c3bf0e
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 782851277
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc332003830e0304cc100c00cc3004c3d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 782851477
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8cc1f304c3d30040c100c00fcc3f30c1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30c3b30e003b00e3038f0e
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 2062867217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c380ce03ccc3d00c00c13304332
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 846723217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccbcc130cb0c100c3c010304cc1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf30e3cc8c0e0c38f0e
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 2190723217
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c30300304332
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 3470723217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320ccb0c13307c0100c30010307cc1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f30cfc3303ccf0efc3830e303bc0ecc3b033
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 4750723217
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0320ccb332c304cc100c0c010307cc1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3303cc33f0cc0f33c3bf0ec03830ecc38033
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 8590723277
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f30cc30e00cfc330cc8cc100c8c0100c000c030400e
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 8590723337
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c000c0304332
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 8590723357
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff0cc0f300cc00e0c38c3300c80c1330400100c000c3004332
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 8590723397
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33330433200c000c030430e
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 8590723477
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f304c320cc80c1c30703c00c003cf004cc1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc0f30cfc3303ccf0efc3830e303bc0ecc3b033
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 8590723537
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c3f30c380f3303cfc133043c10cf003003c003c0304332
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 8590723557
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c003c0304332
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8590723597
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c003c0304332
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 9870771217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cc00d00c00c13304332
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 9870851217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c3f30c380f3303c33d3f0403d330403003c00c10f04332
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 14990739217
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8332f33700d333403233040c1c30400100c3c303007cc1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3ff0cc03330cc0f33c3830ecc3800e3ccbf32c03bf0e
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 14990747217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8ccdf334332c304cc100c3c300307cc1
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33c3bf0ec03830ecc38033
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 14990755217
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cc103370cd03070c100c0c30f0c0cc1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03fcc38f0eccc8f320c380f3
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 14990779217
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7d294a3d835f4a528f5af7d294a3d002001da8d40085294a3500216a528d4106d294a3d6bde000ec940038003511041a000ec95ef48000180000000006020d480001800000000c805ef78003b25
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x38ed4549000f4a51524003da9454900014a52505af78076a3d7bde01da8f40000ed49417bde3b528f60d78ed4a3d6bde3b528f5ef7da94a3d835f6a528f5af7da94a3d041a3b528f60d78076a3d
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70559287869) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1af7d2947d3041b4a51f4e0d7d2947d300216a51aac00800036ab00214a51aac0080ed46ab6bde000123c0005a8a81e041a000123c000006a81e00014a48e080005a9238200014a2a079ef7800048f
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef780037db835e000df6daf780037db6bde01d9f4c10680767d3835e01d9f4def780767d36bde3b51f4c1068ed47d3835e3b51f4daf7da947d3041b6a51f4e0d7da947d37bdf6a51f4def78ed47d3
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128108668883) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b0ed4b5294a500018000), (unpackWindows 6 3 5 0x83def6bdf06bc1068000), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70559287869) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128108668883) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 14990787217
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc830e03cccc100c3c300304ccd
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14990819217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbcfdf0f4cfd0ccb0c13307c0100c3c300307cc1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc3f30cfc3303ccf0efc3830e303bc0ecc3b033
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 14990827217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8cfdf3f4332c304cc100c3c300307cc1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33c3bf0ef03830ecc3b033
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 14990835217
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3320c380f33304cfd00c3c300307cfd
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 16270723217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f323038332ccc8f32c304cc100c3c010307cc1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3fc3b0330c3b30e3c38c33
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 17550723217
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb332c304cc100c3c010307cc1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33c3bf0ef03830ecc3b033
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 21390723277
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc33200380c100c00cc330430e
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21390723297
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc10f040cc00c00f00fc03cc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03f0c380f30fccc3f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21390723337
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30e03ccc3f0304cc100c03300330332
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21390723397
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e0cccfc133043c10cc83cc3f300cc00c00f033300c1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfcff333cc3f330fcf3f
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 21390723477
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbcc10ccb33203070c100c00fcc3f0cc1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3fc3b0330c3b30e3c38c33
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 21390723537
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03cc3320c383f30f040c133040fc00c03f00ff0fc1
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21390723557
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc30e03ccc3f3f04cc10f043fc00c00fc0304332
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21390723597
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30c380f330fccc13f043fc00c00fc0304332
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22670771217
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30e03ccc3f33040cd00c03300304332
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 22670851217
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03cc3320c383f303f43c13f040c100c03f033043fd
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 23950731217
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f0c380ce03ccc0d0cc80c100c303033040f2
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1166731277
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332f334c0d333403233040c1c30700c00c30303007cc1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c3830ecc3bf0e0038ff2ffc83f203cb0f2cfcb00e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1166731297
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbccd3034ccd0ccb0c1330700c00c30300307cc1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cff0ecc38f0e00ccff2ffc83f203cb0f2cfc830e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1166731477
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332f337c0d3334c3233040c1c30703c00c3030f007cc1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c3830ecc3bf0e3038ff2ffc83f233cbcf2cfcbc0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 1166747217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320ccbccdc0cb3323034cc1f3040c100c0c01c304ccd
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3fc3b30e3c38033c03bff2003b3f2c3c83f23fc830e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2446755217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbccd0ccb3323307cc100c00c1c304ccd
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ff0e03cf0f30c3b30ecfc8ff2ffc8f0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 15246755217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbccdc334ccd0cc8cc1f3040c100c0c30c3040cd
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03ffc380f3c3cc30ecc38ff20fcb3f2ffc8f0e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1166811277
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb332f3f4c3d33f703233040c1c307c0c00c3c303007cc1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c3830ecc3bf0e0038ff2ffc83f203cb0f2cfcb00e
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1166811297
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30c3b033f3c833233c83f233f4cc1f0f7c0c00c3c300307cfd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1166811477
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307c3d33f7c0100c3c30f0f00c1
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03830ec0cc3f20cc8cf2f3c8c0e
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 1166827217
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30ec0ccc0ef3c83f2f03833233f7c323304030f0040c1f0f4cf2
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 2446835217
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8cfdf3f4cc100c30300307cc1
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f3c3ccf0e3fcbff20c3bf0e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15246835217
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0fc3320fc830e3304cfd00c3c300307cfd
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 222723217
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc332003830e0304cc100c0c013c04032
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 1566723217
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c0332000c000c10c304030e
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 2) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2846723217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003c003003830e0c0c0320304cc10c040300004c013c04332
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 4126723217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30003c0c0300c38000300c0c003200cc800c1000c030010c304000e
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 2) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 14366739217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc100343013c040c133c000100c0c303cc0c01
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0030c0c0c30cc800e03343cd00c830e
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 14366747217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34cc10334cf000c0c303cc00c1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc003003830e0338303
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 14366755217
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030e0300c03030c30400cd000c03030003040332
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 14366771217
noncomputable def c312tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa39638c63c28e580038f0a39601c63c008a0e3cbb8000000006028e58000180022801f2ee008a463cbb8
noncomputable def c312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x111e5f1451474631e2d00103e5f1451470071e2d0000000c8040038003611451c000f8b51470e31e2d
noncomputable def c312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810458609904) c312tll c312tlr
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x451d18f177d147007c5df451c38f177c004006ca4b02283e5dccc08a47977330011cbb292d147000058f0000364900c0005d924030001cbe368800dc79766100000190e08000006c91e0001cbb25b808a0003733
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3640227425) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8c7838f003e47971f2f18c47188071e5d801b00018000), (unpackWindows 4 3 5 0x2288a380040000), c312t⟩
theorem c312tll_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tll.values = true := by
  decide +kernel
theorem c312tlr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tlr.values = true := by
  decide +kernel
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810458609904) c312tll c312tlr (by decide +kernel) c312tll_closed c312tlr_closed
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3640227425) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 14366779217
noncomputable def c313tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3a0000f8b51470003e2dd51c000f8b40000003201000000006028e58000180741600006000038003611
noncomputable def c313tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd53201f196408c807c659453201f1965147007cb4106a801f2ce51aa007cb39d6a801f2ce7547007cb41
noncomputable def c313tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37044603705) c313tlll c313tllr
noncomputable def c313tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6a83e5b2e81aa0f96cba46a83e5b2e8000006c91e46b201f19675ac807c65900000190e0808a0f96cba
noncomputable def c313tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a83e325980040f8c96602283e325991ad0f96cd200343e5b34808d0f96cd206b43e5b34b5ad0f96cd2
noncomputable def c313tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090088146) c313tlrl c313tlrr
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115025102425) c313tll c313tlr
noncomputable def c313trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x451c000163f5ad0f8c9660000364900c1ad0f8c966d6a83e3259800d0f8c96602343e325991ad0f8c966
noncomputable def c313trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2343e3292c004006ca4b00343e3292d1aa007c7330001c64b48c08a000373306a801f1ccf5aa007c733
noncomputable def c313trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811056096655) c313trll c313trlr
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd51c000e1cd1ad7192d6bd6b5c64b5ac08d7192d6b0011c64b5ac00d7192d6b06b5c64b5af5ad7192d5306b5c64b54d1ad7192d530035c64b54d1ad0f8ca4bd6b43e3292c0047192d530235c64b54c0007192d6b
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115175115339) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1213881436518) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f1801b00018000), (unpackWindows 14 3 5 0x35ad235a06b4046800d6b5446a80d5008a51d0d51c8a380040000), c313t⟩
theorem c313tlll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlll.values = true := by
  decide +kernel
theorem c313tllr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tllr.values = true := by
  decide +kernel
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37044603705) c313tlll c313tllr (by decide +kernel) c313tlll_closed c313tllr_closed
theorem c313tlrl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlrl.values = true := by
  decide +kernel
theorem c313tlrr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlrr.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090088146) c313tlrl c313tlrr (by decide +kernel) c313tlrl_closed c313tlrr_closed
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115025102425) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trll.values = true := by
  decide +kernel
theorem c313trlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trlr.values = true := by
  decide +kernel
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811056096655) c313trll c313trlr (by decide +kernel) c313trll_closed c313trlr_closed
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115175115339) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1213881436518) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 14366787217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030e0300c03030c30400cd000c03030003040332
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 14366795217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030e0300c03030c30400cd000c03030003040332
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 14366819217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4f3dfcf4c3d3307cc1f0f7f0133c3c013cc003030c3c30fcc00c1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3f030c0030c0c03f3c3bc0e0c38332f3f43fd303bf0e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 14366827217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233040fd0ff4cf000c0c303cc00c1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc0030c38f0e3338303
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 14366835217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0c30400fd0c3f7f030000c030303c0c000c1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f000fc303f3c0fc030300cc8030e0300c00c3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 15646723217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc3030c38003030ccc10cc8f0100c0c01030400e
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 16926723217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00c380c0300c0c303200cc800c1000c0f0010c304300e
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23326731217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00c380c0300c0c300d00cc800c1000c0c0300c30400f2
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 734731277
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc380c33033340332003c800c10c3043330000c0c03000c30300d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 734731297
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc0000cc00303330000c03030cc0c33330
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033730c10033700c1c0c30c30c0030430c1
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030ec0cc8c33200c383ccd033370ccd333340332
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc3c33003cf0c33000ccc033030cccc33
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 734731457
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330cc8cc1033400e3c0433c3004f3000c0c3000f00c1
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 734731497
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc304f03c00cf000c10ccc0c03c000c0f030fc0c3c03c
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf3033fc0cc0c33033340332cc334f0cdfc334030e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 734731577
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc3c33f000f333000c303030c0f30
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc80f20c38f0d3304fc130340cd
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 2014755217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c033003c3323f040cd0c38cc10fc00c13cc003030c033003c03c1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 3294755217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043013c0400100c0c303cc0c01
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c033003c00e03340320cc830e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 4574755217
noncomputable def c329tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30430010030700c10ccc33330000c03030cc0c0f330
noncomputable def c329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8cccd0f3340032303340ccd0c03400cdc03370ccd
noncomputable def c329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c329tll c329tlr
noncomputable def c329trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cf030e30c3800330003b000e30cc800f2c03c8030e
noncomputable def c329trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30fc003c030fc0c3c3c33030cf0c33330cc000f
noncomputable def c329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c329trl c329trr
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c329t⟩
theorem c329tll_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tll.values = true := by
  decide +kernel
theorem c329tlr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tlr.values = true := by
  decide +kernel
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c329tll c329tlr (by decide +kernel) c329tll_closed c329tlr_closed
theorem c329trl_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trl.values = true := by
  decide +kernel
theorem c329trr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329trr.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 2) c329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c329trl c329trr (by decide +kernel) c329trl_closed c329trr_closed
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 16094755217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c3833200380333304f010304f3000c0c3030040cd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 17374755217
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c13c00400c1c03073330000c330300ccc3f330
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323f3343032cc0cb0ccd3c037c0cd03337cccd
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03300c3b030ef0c38300ef0cc830f2cc3cb300e
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33ff00fc033fc0cfc003fc30cfcc333f0cf003f
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 734811237
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3320c38fc10304cc103f4c0cc3c33f0ccc0030c0c0c303cc0f0c
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 734811277
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fdcc3f430c1cc00400c1cc0f4f00cfc033f030000c0f0300ccc0330c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f033030cf303300c3830333c0ccc0f23003bc032fc3f40cfd00ccbc00e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 2) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 734811297
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccc0f300c380cfd00cc8c0330c304330c003043330000c33030cc030c0fd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 734811497
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3fc0cc0c3300ccbf0fd033f4030e0c304333c003043330000c3f030fc0f0f0fd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 5854819217
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307c01fc040c13cc3f3000c0c30f0c0cf0
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd3cf7f3df304c3df0f40fd
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0efcc8c0e0ccb3323ccbc0e
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c333c0ccc33f0cf333
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 8414819217
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13307c0100c0c303cc3f01
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0e00ccc0e3cf40fd0cc830e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 18654819217
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07cf0f004f3000c0c30f0c3f30
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3d3307cc130f4f3d
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c338tll c338tlr
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcf3330cfc33fccff0e0c38f0e3038ffdfff4332f038033
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21214819217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc103c3c0100c0c303cc3f01
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e3c3803303f4332ff04c3d3cf4c0e
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2014835217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c3323f040fd0c380c1c3c33f0ccc0030c0c0c303cc0cc1
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 3294835217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1fc073013c040c1f0070013004f3000c0c300004301
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0330c38f0e003cf320038c3203f40320cc8c0e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4574835217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd033f730fdcc0f430fd3c3f7300100307f030000c0f0300ccc030c1
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00f0cc3c0c333c0cff0333c03c030e0c0ccc00e00cc8c0f2f003b3033
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 16094835217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f010304cc13007c0100c0c303cc0f01
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00cc03f30fc30e0cc800e3038f0e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part136
