import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c476M : Machine 4 := unpackMachine4 103477577
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c303030f3c31
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3fbc3ef0f7c0230f80fe
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 167477577
noncomputable def c477tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c4c031f00c4f33c0ccf3333cfccf0c33cfc0f0033cf00f0003000cc0c03c3c0f3c33c
noncomputable def c477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf7333d3ccf7c33dfc0f4c33d0ccf7c03dff3c4c03d033c400f13c3c7f0f13f3c4f03d
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c477tll c477tlr
noncomputable def c477trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3fbf33e0c3fbf03eff308303e0ccfb3cc2033083cc23c30bf0020c30b30c2fc308fcc2
noncomputable def c477trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30cf0c3fc00f30c3fc30ffcfecf3f8fcfef33fbf0fe033f8ccfe0f3fb3003
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c477t⟩
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tll.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlr.values = true := by
  decide +kernel
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trl.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trr.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 295477577
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f70f130f7c3100c0c3cf0f00f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfe30f80fec3fbcfe
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 423477577
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 487477577
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef00c0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 551477577
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f8c3ef0f8cfef0f40f130f7c3c00c0c3cf0c7c02
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 807477577
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 871477577
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 935477577
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1191477577
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fef008c3e33f80f130f7c3c00c0c3cf0c7c3d
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1319517577
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7cf130f7f31fcf3c3103c733cf0f033cc0f00300cc003c30f0f3c
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333ccfefcf80fef3fbc3ef308c3e030bf3df00bf023308f3e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 3879517577
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0f130f7c3d30c7c3100c0c3cf0f00f1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3f8cfec0f8c3e03fbcfe
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 7719517577
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3df3c7f3103c4c3dfcf033c3cf0c3c00c0330f0f3c31
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3f80fe33f80cf3cf8c3ef0f80c2f00bf02f30bf3e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 10279517577
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f4cf1f3c7c3dfcc7f3cf0c7c3c00c0c3c3cf00f1
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3f80fe33f80cf3cfbc3e0cfbcc20c0bf0230fbf3e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 14119517577
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f8c3e03fbcfef0f40f130f7c3c00c0c3cf0c7c02
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 15399517577
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f8c3e03fbcfef0f40f130f7c3c00c0c3cf0c7c02
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 16679517577
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfef0f80fef3fbc0230f7c3df0c403030f3c3c03c4c3e
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 20519517577
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7f3c0ff0ffc30f3c3c00c03300fc0f3c
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4f3dfcf4cfdffc4c3d03c7cf10fc7c3d
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03f8c3ef0f8f3ef3083c2fff7c02fc0bfc2
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff80fff3f83fe3ff8cff
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 23079517577
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f1f0f0f3c00c033030f3f3c
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4ffdfff7f3d30f7c3d3cf4cfd
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3ef3083c2ff0bc3e
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0ff8ffefff8cff
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1703365597
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3103c7f3cccf0f3cf0c4c3cf0f003c00c0330c0f033c
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033fc3e3cfbcc2f00bf0230fbf3e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1831365597
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1fcc7f3cf0c40f1ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30c0c3330c0cf3cfbc3e0cfbcc20c0bf0230fbf3e
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2599373597
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033fc0230fb0cf00340f1c3c7c3c00c0c3cf0c700d
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 2599389597
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c303030f3c31
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc3ec034002f00bc3e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 2599413597
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1520000a0400000032812a660b2bba000280caee8000bda2bba0a99f6caee84cd20059b3000075caec00152aed1b300548006694000000006000002bae180000aaebb291334abb66cc
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133d2bb6535015265766e405d2bb45354cd2aeda6a405d00065354cf400594d4054abae9a94cd2aed26a4000515d7150000e574a04000195d7154cd2001a6a533480169a9
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123482753) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2699d15db529a676576d48a99d95da3a2a6665768e8a99d15da3a9a666576d48002800048e000aaeb92380082bae565015365766e4054d95d74d2a4a0000c0a6998000b1a
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9982cdd272a67db3749c00280cdd272a67db293d800075d9817000bda3749c002f5ca4f62a67da293da699d95db5a9a666576d6a699d15db5a2a6603293d8a9982ca4f6
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652544961370) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22768114105) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2caed15d32baaed800b2bb4575ddb28165768aeb9403280030000), (unpackWindows 5 3 5 0x15334cd202a40028000), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123482753) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652544961370) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22768114105) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2599453597
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c7c3c00c0c3030f3c31
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc3e03f70fdf0080cf
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2599461597
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccf30fb03df0080cfc3c7c3103c7c3c00c0c3c30c403d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 2599493597
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4f031003c40ff13c0f033fc000c030f003fc03ffc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c33fe0fff830cf3fff7f00200ff4f3fd03ff4303e
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 2599501597
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf30fb03df00bc3ef3c40f133c7c3c00c0c3cf0c403d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 3879365597
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccf30f803ec0f80cfc3c7c3103c7c3c00c0c3c30c7c02
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 5351365597
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f133c7cf1f0f3c3100c303030f00f1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f30fbc3e000f00f
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 5543365597
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c303030f3c31
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f30fbc3e000f00f
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 5927365597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333f00f00cc00f033fc0203c70f130c403030f3c3cf0c4c3e
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 6247365597
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccfc03c033003c0cff0080f1c3c7c3c00c0c3cf0c4c3e
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 7783365597
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4f3cfcf3c3130f3c3c00c033000f033c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3ef00bf02f308f3e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 7911365597
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4f3130c7c31fcc433c3cf0c3c00c0330f0f3f3c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c33cfbf3e033cc3ef0fbcc2f00bf0200f833e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 7975365597
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c02f0c7f3103c433c3cf0c3c00c0330f0f3f3c
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f0c3c0cf3cfbf3ef308c3ef0f80c3
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 8103365597
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7f3cf0c7f31f0f033c00c033030f0f3c
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0c3033cccff0f8f3efc0bcc230fbf3e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 8167365597
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf1f0c4331fcc433c3cf0c3c00c0330f0f3f3c
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3efc08cc2f308f3e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 8231365597
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7f3cf0c7f31f0f033c00c033030f0f3c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ff3e030c0cf30fbc3e0c0bf02f308f3e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 8295365597
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c02f0c7f3103c433c3cf0c3c00c0330f0f3f3c
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c303030c0cf3cfbf3ef308c3ef0f8003
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 8423365597
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7f3cf0c7f31f0f033c00c033030f0f3c
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccff0f8f3efc0bcc230fbf3e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 8551365597
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7f3cf0c7f31f0f033c00c033030f0f3c
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3033cccff0f8f3efc0bcc230fbf3e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 8615365597
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf1fcf3c31fcc7c3c0cf003c00c033030f0f3c
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303cf0f033cf3efcf8c3efc0bcc2f0f80f3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 8935365597
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30c33c303e033cc03f33c0c400f1000c0f03c00cf3f002
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 8999373597
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f100fc433f13c3c7f031003c7f0f1fc0f3c0f03c0f000f0000c3c030303c0f031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3c3fbf03e0c3fbf0fefc008f30dfcc34030d3c037f00d0cc34303e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 8999381597
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff0020c0f800f1000c0f03c3c0c4030d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 8999389597
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1fc0c400f1fc0f3f3303c0f0f031cccc3c3300ccc30330000c0033030cc0f330
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30dc0c34c30dff3c73cf13f3c4030df33c70cf1333c7f0f1cc3c4f0f1033c43cf1
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c20030b00c2ff3373ccd3f337f002f33370ccd33337f30dccc34f30d033343ccd
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cffccfb333e3ccf830cff0cfb033e30cfbf03e0c0f8f03e00cf8333e
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 8999413597
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313ccc4fc3c000c00c303c0f0f33c
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0c0f83c3e0c33ff0c2fc00bfc02fcc0bfcc2
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 8999429597
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d3f0c4f331003c4f33c000c0f03c3f0f0f031
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0c0f83c3e0c33ff0c20300bfc02fcc0bfcc2
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 8999461597
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf430f13c3c7f0f13c0c7f031000c0f03cfc0f000f1
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cffc0f830cf3c33c303e3ccf7f33dfc008f03e
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 8999501597
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf1ff3c4f0f1fc3c40cf13c0c7f031000c0f03cfc0f000f1
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f430fd3c3f40cfd0ccf4f33d03fc4f03d00cf7f33d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0083ffd3fff7fffd3cff7f3fdff3f403fd0cff40ffd
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c3ffe0c33cf0cf0c3f83cfefc0f8333efccf833fe
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 8999509597
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d3f3c7f0f1033c7fcf1003c4f031fc0c4f03c000c00330fc0f0f0f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cfff3f83cfe3f3f830cffccfbf03e0ccf80cc2fccf7f0020c0f80cfe
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 10279365597
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f00bf3103c4cf13cf3f3c00c0c3cf0f3c31
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff3e033cccff0f833efc0bcc230f8f3e
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 11623365597
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc31ff0c4f0313ccf3f33cfc0c7f03c3f0f00330000c00c303c0f3fc3c
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30bfcc2fc00bfc02fcc080cf13f3c4f0f1fccc400f1fc3c7fcf1
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03c0c0f0003c300f3c03ff33e0000ffc3efc0f83c3e0ccf80c03
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccf3c33ff0cf0f33cf30ffcc3c030f3f03ffc0f0cc3c30cf
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 11751365597
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc20c0bf0200080f1f3c7c02f0c4f3cfcf0c3c00c0330f0f3f31
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0030c0cf3e30fbc3efcf8c0f
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 11943365597
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbc0203c7cf1fc0bf3cf0c7c3c00c0c3c3cf3f31
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c0033cfbf3e0c0fc0f
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 12007365597
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c00c003c30f033c
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c0bcf10cc7f3103c4c02
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cf3ef308c3ef0fbf3e
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 12071365597
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf308c3ef00bcf1000bf02fcc7f3cf0c7c3c00c0c3c3cf00f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c0033cfbf3e0c0fc0f
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 12327365597
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2f00bf0233c7f3103c7cf1f0c7f3c30c7c3c00c0c3c3cf0f31
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003ff3ef0f8f3e00cfc0f
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 12391365597
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3308f02fc08c0203c7cf1f00bc313cf3f3cf0f003000f0c3c0cf3f31
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3fcf8c3ef0f8f3e00ccc0f
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 12647365597
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbc0203c7cf1fc0bf3cf0c7c3c00c0c3c3cf3f31
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c0333cfbf3e0ccfc0f
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 12711365597
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30bcc2f0080f1f3c7f02f0c4f3cfcf0c3c00c0330f0f3f31
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003ff3ef0f8f3e00cfc0f
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 14119365597
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3e03fccfff0c40f100c0c3cf0f3c02
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 15399373597
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef037c02f0fbcf103c4cf1f0f0030c0c0c3cf0c4c0d
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 15399389597
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cd03c70f13037c3c30c7c3000c0c3030f3c31
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3e03ff0fff00803e3337ccdc00b03e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 15399429597
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fbc0200fbc3e3037c3103c7c3c00c0c3c30c7c0d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 15399437597
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3f30f803ff0ffc0d03c4c0d30c403030f3c3cf0c7c02
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 15399453597
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff008cfdf3f4c3e30f7c3103c4c3c00c3c30f0f3c3d
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 15399461597
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15399469597
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 15399501597
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffe03fccfff008c3e0ff4ffdfff4cfe
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 15399509597
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f8c3e03fbcfef0f40f130f7c3c00c0c3cf0c7c02
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15399517597
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 16679365597
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0f80fff0c40f100c0c3cf0f3c02
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 18343365597
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 18471365597
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc0330fc0ff30f80f1f00bc3c00c0c3cf0c7c3e
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 18727365597
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 18983365597
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c40f1f008cfc00c0c3cf0f3cfc
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 20583365597
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc008303e03f0cf031000c0f03c00ff000f1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 20967365597
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4033103cc40f3c000c0f03c00cf003fc
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc0cc303f0c3fc20c3083cc20cf08303e
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 21031365597
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4f0313f0c4ff313f0f0ff3c000c00c303c0f003fc
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc3c3e03f0c30fffcf0bffc2ff0080f02ffc08303e
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 21095365597
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f002ff008fc313fcc400f13fcf003fc000c0f03c3f0f0f031
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc0f0303f0c30ff0f0f80003fcf0bffc20c0f80c03
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 21415365597
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0c0f80ff30c3fcf031003c403fc000c0f03c03ff3f002
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 21735365597
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc008303e03fccf031000c0f03c00ff000f1
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 21799389597
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c3c00c0c30f0c3c3c
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc334c0dcfc4ff1ffc7c0d
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbc0200fbfcd0f373cd3f37002
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffcfe03fb0fe33f80ff
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 21799429597
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c4f3c00c0c3cf0f3f3c
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f37ccd0f37c0d0fc4ff1ffc7f0d
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbcc2f008302fc0bfc2
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffefcf8cfef3fbffe
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 21799453597
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40f1fff3c310fc4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc3e33fbffd0ff4ffdf008ffe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 21799461597
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0c3cf0f00f1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e3ff7ffdf008cfe
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 21799469597
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f1f0f7c3100c0c3cf0f00f1
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfefff7c0230fbcfe
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 21799477597
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff0020c0f800f1000c0f03c3c0c403fd
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21799493597
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd3c0c400f103fc433fc000c00ff03c0f03ffc
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc3ffe0c3fc303e3cff4fffdfc00833fe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 21799501597
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0c3cf0f00f1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ff80ff33fcc3e3ff7ffdf008cfe
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 21799509597
noncomputable def c568tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c568tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3d0fc7ff1f0f4cfd
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c568tll c568tlr
noncomputable def c568trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83c2f00bf02f30bfc2
noncomputable def c568trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tll.values = true := by
  decide +kernel
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tlr.values = true := by
  decide +kernel
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trl.values = true := by
  decide +kernel
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568trr.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 23079429597
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0df3c4ff1ffc7f0d
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0f83c2f00bf02f30bfc2
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffefcfbcfe0ffbffe
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 23079437597
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f1f0f0f3c00c033030f3f3c
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bfcdf00bf023337ccdf034f0dfc34fcd
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfef0f8f3e0f0bfc230fbf3e
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff0fc33ffff803f30fcf3f
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 23079453597
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cfcc3cf000c3c300cc3ff0
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbfc230fbc3efc0bcc23ff7ffdf0083c2
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffef3f83fe3ff80ff
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 23079461597
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f7c3df3c7ff1fcf7f31fcf3c31f0f00300cc0c3c3cf00f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffef3f83fefff8f3e30fbc3e0f0bc02fc0bcc2ff0bf3e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 23079469597
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f7c3df3c7ff1fcf7f31fcf3c31f0f00300cc0c3c3cf00f1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffef3f83fefff8f3e30fbc3e0f0bc02fc0bcc2ff0bf3e
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 23079501597
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3d0fc7ff1f0f4cfd
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0f83c2f00bf02f30bfc2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 23079509597
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f3cf0c7c3c00c033030f0f3c
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7cfd3ff7f3df3c7ff1f0f4cfd
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c575tll c575tlr
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffef3f83fefffbf3ef0f8f3eff0bf02f3083c230f8cfe
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 23079517597
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008ffdfff4cfdffc7c3dfcf7cfd
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8f3efcf8c3ef3083c2ff0bc3e
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe03ffcff
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 24807365597
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00200cc40f31003c40f3c000c0f03c00cf0f031
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0fc30c3fc303e0f30833c20ff080cc3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 24871365597
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc008fc313fcc400f13f0f0ff3c000c00c303c0f0f031
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fc30c3fc3cfffff08303e03c0bff02fcf083c3e
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261122) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261122) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 21223557217
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c3c3100c0c3003c00f1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfef3fb033c337c023037c0d0334c3e
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 103573297
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf003f008c0df034c3e03c7c0cf0c700c00c000c30330f1
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 295573297
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf003f008c0df034c3e03c7c0cf0c700c00c000c30330f1
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 743573297
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c33f00c00c33300cfccc0300c3c0333330f0cc03330c0cc00030cc0c0033030cc0f330
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1fc3c700f13c3c40cf1fc0c7f30c3c0c7330cf0c30330c3cc3000f1
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc008fccdff3343ccd33337cccdcf3340ccd30337c0cd3c0373cf13f3c7fcf1fc0370ccd
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3f00cff33e300cf333efc0f8333e3ccf800f3
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 935573297
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc3ef037c0200cf0f1f0c40f13030030003300cf030c0d
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1319573397
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0020c0f800f1000c0300c3c0c4f00d
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 2599573397
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0003cf00d0c00bf0023c0c400f1000c0300c000c4000d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 3879573397
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8000f000083002fc00800f1000340031000c0300c3c0c4f00d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 2) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 7719573397
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0020c0f800f1000c0300c3c0c4f00d
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 8999573397
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0003cf00d0c00bf0023c0c400f1000c0300c000c4000d
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 10279573397
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8000f000083002fc00800f1000340031000c0300c3c0c4f00d
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 14119573397
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2297824c5d0001e0331740a97824c5d02a6365da892298b176a24000b65da892298d976a24000ac5da890a98824ca248a6209328900005976180000000006000003176180000a0332890a98b176a24
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x153262ecf5314c98bb3d4c52004a2c405480066154c52001a2c4000198bb3d0000000ca06297d9765d001520000a04007d9765d02a5ec5d9742297b1765d02a5f65d97400002ec3281
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2065130960) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb65d923a298800091a000a0001239314aecb8d92a4a0000c08002b17648e4c53262e365314998b8d90153262e36531480126450152bb2ecf5314aecbb3d0152662e364054aecb8d9
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152bb51f1d314aed47c701532651f1c00019947970000bb51e5d314c9947c78a6365d92ba298b1764ae2a6365d92ba298824c4ae8a6203312b8a98824c4ae2a62c5d92ba298800094a
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728132011182) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49068861) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2cbb3176002409300662ecb9316662c0030000), (unpackWindows 6 3 5 0x229895314c5202a40028000), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2065130960) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728132011182) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49068861) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 16679573397
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3002fc008303e003c4000d000c0300c3c0c4f00d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 20519573397
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe000fcf00dfc008303e3c0c400f1000c000f00c03003f1
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 21799573397
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff0020c0f800f1000c0300c3c0c4f00d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 23079573397
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d3f03403313ccc400f10f030f031000c00c300c030fc31
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff0c20c0f83c3efcc0800c23cc37f002ff00830c2
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 103573497
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc3e300fc023037c0d30f8cf1f0c40f130f0030c0c003cf0f3cf1
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 295573497
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f003300cc3ef037c02000f0f1f0c40f130f003000f303cf0f0c0d
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 743573497
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c3130f3c3c00c3c3000f033c
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cfc02f034ccdf334c3e
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 935573497
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f037c0230fbc3103c4c3c00c003cf0f0c0d
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 2599573597
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c037f0020c0f800f1000c0303c3c0c4000d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
