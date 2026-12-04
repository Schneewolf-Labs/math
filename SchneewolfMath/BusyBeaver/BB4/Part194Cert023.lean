import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2344M : Machine 4 := unpackMachine4 1336439357
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330f000c3030ccc33f0
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1f0c4f31fcc4cf1
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2344tll c2344tlr
noncomputable def c2344trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80fe33fbffd33f43fd3ff43f2
noncomputable def c2344trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f3ffbffef03cccf
noncomputable def c2344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2344trl c2344trr
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344trl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344trl.values = true := by
  decide +kernel
theorem c2344trr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344trr.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2344trl c2344trr (by decide +kernel) c2344trl_closed c2344trr_closed
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1336439377
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffdffc7cf10fc4cfd03c73ccf0c700c00c3030c330cf1
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef03fccf0ff8cfef3fbf32f0c8f320fc8ffe
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1336439437
noncomputable def c2346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cc3f0cfcf0c303c00c303030c0c3c
noncomputable def c2346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf13ff3ffc03c7cf1
noncomputable def c2346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2346tll c2346tlr
noncomputable def c2346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbffd0fcb3f20ff73fdc3f4cfdf3f4ffd
noncomputable def c2346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffff8c0f0ffb3fe3ffbc0f
noncomputable def c2346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2346trl c2346trr
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346tll_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tll.values = true := by
  decide +kernel
theorem c2346tlr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tlr.values = true := by
  decide +kernel
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2346tll c2346tlr (by decide +kernel) c2346tll_closed c2346tlr_closed
theorem c2346trl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346trl.values = true := by
  decide +kernel
theorem c2346trr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346trr.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2346trl c2346trr (by decide +kernel) c2346trl_closed c2346trr_closed
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1336439477
noncomputable def c2347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c3f33fc00c3030c0f3c31
noncomputable def c2347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdcfc4ff1ffc70fd
noncomputable def c2347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2347tll c2347tlr
noncomputable def c2347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfeffc8c3e33fb3f2fff4c320fc8ff2
noncomputable def c2347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0fcff8ffefffbc0f
noncomputable def c2347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2347trl c2347trr
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tll_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tll.values = true := by
  decide +kernel
theorem c2347tlr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tlr.values = true := by
  decide +kernel
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2347tll c2347tlr (by decide +kernel) c2347tll_closed c2347tlr_closed
theorem c2347trl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347trl.values = true := by
  decide +kernel
theorem c2347trr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347trr.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2347trl c2347trr (by decide +kernel) c2347trl_closed c2347trr_closed
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 1336439497
noncomputable def c2348tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000bbc4a04efa2eeb6dc04e83badb728da2eeb6dc04e8bbadb7013a00036dca3683badb70ef40000180000000006028d40000180a368000db70efa0eeb6dc
noncomputable def c2348tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98eebbd16d1abbaef467468eebbd16d1a3baef45f468eebbd101de3baef45f468003ba19d1a000ee840002ef199d000ebbc5e540000ef199d6d1a000ee840778003ba1
noncomputable def c2348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538325) c2348tll c2348tlr
noncomputable def c2348trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x380778be000f75de2f8efa5d775b604e801dd6da8da5d775b604e975dd6d80005e25382a36801dd6d8009aeebbd19d1abbaef44077aeebbd100000194e08efa00775b6
noncomputable def c2348trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1df75de91c009dd77a477d1b75de8be746dd77a2f002601de91df468077a2f9d1a01de8bc077800040f6d1a000103e746800040f6d1a01de8bdb46dd77a2f
noncomputable def c2348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98007246) c2348trl c2348trr
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149277678545) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x175dc03baef15dd63bac0018000), (unpackWindows 10 3 5 0x13a1df4a368004c077ce8d7d1ada340038000), c2348t⟩
theorem c2348tll_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tll.values = true := by
  decide +kernel
theorem c2348tlr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tlr.values = true := by
  decide +kernel
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538325) c2348tll c2348tlr (by decide +kernel) c2348tll_closed c2348tlr_closed
theorem c2348trl_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trl.values = true := by
  decide +kernel
theorem c2348trr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348trr.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98007246) c2348trl c2348trr (by decide +kernel) c2348trl_closed c2348trr_closed
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 2) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149277678545) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 1336439537
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f1c3f33fc33c4ff0ffc0cf000c3030f3c303c
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33c3fe3ffbffd0ff4ffd0fcbffe
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 1336439557
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4cfdf3c43f13fc73fc03c703c00c3030c3f0cf1
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf0ff8ffe3ff7ffd0fcbffe
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 1336439577
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff7f0fd0c3f4f0fd03ff400f13c3c4c0fc000c3c030f03f3f0f1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c03ff00f0cf3c33fe3cff8f3f200fc833f2fcfcbf3fe
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 2) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 1339639237
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf133f70f1cf300f133c40ccc33000c00c3030c0303cc
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fffecff8ffef03cff2ffc83f23ff7ffdcfc83fe
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 1339639297
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b6580037e53d763cc6b3775d8f31acdb2de000f286b660003ca101de000f2840038f31acd0000000ca04f5b0003664dd6c000d990ef4000018000000000602cc400001805bd000006000038003795
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bba8079b47b2de000103c07a8079b47ad98000103c07ae633ddaaeeb98cf768077800040f000e01e62f8f5b00795b2dd6c01e56c8f5b0f319ae000198cce080000f3199edd6c3cc66bab6580798be
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cc40018000), (unpackWindows 12 3 5 0xdd767aef75b1eb6aeea03d6cb780efad995b2c0038000), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 1339639337
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c40f133c70ccc03330ccf330f03cc3f30f0c0030c0c0c30ccc33f0
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03fffe303cf0f0ff8ffd0fc8cfdffc40fdf3f4ffe
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 1339639357
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf1fcc40f1f0c73cc30c4f31cc333f0c03333000c3030c3c30cc
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccffff83fe3ffbc0f33f83f203f8cfd3fc7ff13ff7cfe
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 1339639377
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffd33c7cf1ffc73ccf0c700c00c3030c3300f1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3ffbffef03ccfef3fbf32f0c8f320fc83fe
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 1339639437
noncomputable def c2357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f3c3000c303030c303c
noncomputable def c2357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7ffcf3f33fc3ff00f1
noncomputable def c2357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2357tll c2357tlr
noncomputable def c2357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8ffdc3f4cfdf3f7ffd
noncomputable def c2357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fffe0ffb3fe3ff8c0f
noncomputable def c2357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2357trl c2357trr
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tll_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tll.values = true := by
  decide +kernel
theorem c2357tlr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tlr.values = true := by
  decide +kernel
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2357tll c2357tlr (by decide +kernel) c2357tll_closed c2357tlr_closed
theorem c2357trl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trl.values = true := by
  decide +kernel
theorem c2357trr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trr.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2357trl c2357trr (by decide +kernel) c2357trl_closed c2357trr_closed
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 1339639477
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323ff7ffd33f4cf1f3c7cfd03c73fcf0c703c00c3030c3f30f1
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccf3ff83fecffbffe33f80fec3fbff2cfc8ff230fbcfe
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 1339639537
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c3f33fc03c4ff0ffc0cf000c3030f3c303c
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33c3fe3ffbffd0ff4ffd0fcbffe
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 1339639557
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c70fc00c3030c0f33fc
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33c3fe33f4ffd0fc8ffe
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 1339639577
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3abe80035b5bf56000f6840778003da1000e000de54f7c00036ec0000000ca057d58003da13df03dc6b30f7c4671acceaf03dc6b30ef4000018000000000603ab40000180eaf119c6b33abc00036ec
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf7eee338ae3dfb38ce2bbabeee338ae00003dc66780006e33382000119c667babece338ae00000194e0babe8f715d53dfa3dc5757abec6715d5000f19c6f340038f71bcd3dfb19c57540004e33382
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1064749249973) c2361tll c2361tlr
noncomputable def c2361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2fd5c6719f601efb8d7b897d5c6719f65f57b8d7b8afd5ce35ee201ef38d7b8afd5ee35ee201ee01b7b897d5806dee2bf5601b7b88003ce338de3dfa01ee2b8003807b8be000fb8ce3797d5ce35ee2
noncomputable def c2361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7b807bc475f5601ef11efd5807bc47bf57b8cf11c07bce33c475f57b8cf11c07bee33c475f5738cf11efd5800040f01de000103c07b8f719f65f563dc67dafd58f719f65f56000103efd5ce33c47
noncomputable def c2361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33225644534) c2361trl c2361trr
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4036867111086) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1ef719ce331ee319c40018000), (unpackWindows 8 3 5 0x3dfbd5f407b80efbf56beac0038000), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1064749249973) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361trl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trl.values = true := by
  decide +kernel
theorem c2361trr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trr.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33225644534) c2361trl c2361trr (by decide +kernel) c2361trl_closed c2361trr_closed
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4036867111086) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 1342839237
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03c0fcf0c3f403f20cff803cc003c4000c000c3c03000330f0f1
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 1342839337
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f100f300fcc003c7c3f0000c3c03003cc3cff0
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0fff8f00f3fc3c03f23ffc430fd0f3f433fe
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 1342839437
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fccc3f003fcc0ff0f03c000c3c030fc0c030fc
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f730fd3c3f7f0f1003c700f13c3c430fd
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cf3fefcff833fec0fc8c3f2f0fcb33fe
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 1342839457
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03f20cff8f00f003c4f0f1000c3c03000ff030fd
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 1342839477
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3c0c400f13c3c400fc000c3c030000f003fc
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c33fe00fc8303e0c3f8f00f
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 1342839537
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffc003c7c3fcf03f003fc03ff00ff03ffc0f0f0000c3c0303cfc3c03c
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3c03cf0cf3cf3c03f203fc833fd03fc430fd0fff433fe
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 1342839557
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc40ff1f3ff000f13c3c403fcf0ff3c03c000c3c030f03f00ffc
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3c03cf0cf3cf3c0ff20cff83ffd0c3f433fd00fc83ffe
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 2632439217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f70f133c703100c303003c7cf1
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3f3bfcef00fff20f3b3f2f3c83f23fcb3ce
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 2635639217
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3233c8cfdf3c7c3df3f40f1c3c703100c303030c4cf1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03cfce0f3b3ceff3800e0338ff20fcb3f2ffcb0ce
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 2638839217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8cfd00f7c3df3f70f133c703100c303003c7cf1
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf300fc03f03f3ce3f3bff2cfc8ff20f3bfce
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 2651639217
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf39ce7040000065382000ee83a704003c1d39c1000ee9ce704edb8000695000e000da54ed5000028100000000602ed400001800000000ca05b768003aa1
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6dda000100c076800050f000f5741cd8edb807573601da3aba1780003a7381e000139ce0780003a0e81e0000e9c0e080004e703820001074e0780768005baa
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69010306) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x759ce6e9ce0e9d5d01d5ce8380018000), (unpackWindows 5 3 5 0x1db76dda03b40038000), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69010306) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 2654839217
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43f103c70f133c43f0cfc00f000c3030c3c3031
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd33cbcfdcff4ffdf0f70fd3fc7ff1c0f4cfd
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303ff38c03f00c3cecf38ff20fcb3f2ffc8fce
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffc0cc0ff03cf0f
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 2664439217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cf1f0f40f100c3030c0c4cf1
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffef00c3fe33cbcf20fc8ffe
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 2667639217
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf1f0f4cfdf0c40f100c3030c0c4cf1
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc0333fbcfef3c83f2f0f83fe
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 2670839217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8cfdc0f7c3df3f70f133c703100c303003c7cf1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300fc03f03f3fe3ffbff2cfc8ff20ffbffe
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 2680439217
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c3030c0c70f1
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fdffc703df0f4cfd
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffeffc83fecffb3f233cbcf20fc8ff2
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f300fc03303cccf
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 2683639217
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8ffdfff7cfdc3f4cfdcff703d33c7cf103c4030c0c3031c3c7c3d
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff00cc0f333fffecff8ffeffc83f2cfc8ff20ff8c03
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 2773239217
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f4fcfdfc0f430fdfc3f73031003c7f330000c0f330f00c7c0f1
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffc00cf00ffc03cf3f2fcfcbf0f2f00c8f0f200fcbc0ce
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 2805239217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffdcfff7c0fd3c0f7f03d0c3f7c031cc0c7f3f0000c0f3f0300c400f1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3f300ff03fbf0033c03cf0f2fc3c830f2ffff7c032cc3c803f2
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 2946039297
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1f0f4c0c00c0c30f0c3c0c
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303c3f2f3f4cf2f3cb003
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 2946039337
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03fcf233f4cf20fcb03103c4c0c00c000cf033c3d
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 2946039357
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc0c40f100f7c0c00c000c3030031
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03f00fcf233f40f233c83f2
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 2946039397
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f403100c0c0cf033031
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f203c8cf2f3cbc03
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 2946039537
noncomputable def c2385tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc03ff0cffc0f0f0000c030f0cc3c3f0f0
noncomputable def c2385tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccc3f0f0fcfc3f3f03c300f3c03c3c0f030fc
noncomputable def c2385tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2385tlll c2385tllr
noncomputable def c2385tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc03ff0cffcf3ff0f3fcf0ff033fcccff3f3fc
noncomputable def c2385tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d03fc4c03df00f7c0313fff3fffc300c400f1
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c2385tlrl c2385tlrr
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2385tll c2385tlr
noncomputable def c2385trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fdf0ff433fdccff403fd303f7c0fd0c3f4c3fd
noncomputable def c2385trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f23fff7fffd0c3c83ffd03ff4cffdf3ff73ffd
noncomputable def c2385trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2385trll c2385trlr
noncomputable def c2385trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfcc03cf00f0c33f3003fc3c803f203fcbf003
noncomputable def c2385trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3cf3cffc33c33cfccf3ff3cf
noncomputable def c2385trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c2385trrl c2385trrr
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2385t⟩
theorem c2385tlll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlll.values = true := by
  decide +kernel
theorem c2385tllr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tllr.values = true := by
  decide +kernel
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2385tlll c2385tllr (by decide +kernel) c2385tlll_closed c2385tllr_closed
theorem c2385tlrl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlrl.values = true := by
  decide +kernel
theorem c2385tlrr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlrr.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c2385tlrl c2385tlrr (by decide +kernel) c2385tlrl_closed c2385tlrr_closed
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trll.values = true := by
  decide +kernel
theorem c2385trlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trlr.values = true := by
  decide +kernel
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2385trll c2385trlr (by decide +kernel) c2385trll_closed c2385trlr_closed
theorem c2385trrl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trrl.values = true := by
  decide +kernel
theorem c2385trrr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trrr.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c2385trrl c2385trrr (by decide +kernel) c2385trrl_closed c2385trrr_closed
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 2946039557
noncomputable def c2386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff3cbcfd33c83f203f40f1f0f7c3c00c0c3cc0c4cfd
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  decide +kernel
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 2946039597
noncomputable def c2387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cf00c4333c30cf3c33c3ccf0f03cfc0f0c03c000c00330f00f0033c
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfdff3f430fd30cf7c33dfc3f7c03dfc0f7ccf1f03c40cf1300f4033d
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2387tll c2387tlr
noncomputable def c2387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30ff0c3cc30cf0c30330f3003fc00cf3f2fc3c803f2fcfc830c3
noncomputable def c2387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccffc33c0ccf0f33ff30f0c33ff00fff30cf00f3cc3cf0cf
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64707) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c2387t⟩
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tll.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tlr.values = true := by
  decide +kernel
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387trl.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387trr.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64707) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 3266039217
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f33cbcf20fcbc3d33f703100c3c3003c7cfd
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 3586039237
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f7ccc00c300c3333031
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2f0cf3f233cbcf20fc8ff2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 3586039337
noncomputable def c2390tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc333303ccc3f3303c0c3f030000c03030cc0c03330
noncomputable def c2390tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00c0c033300c3c030c00c3fcc3ff3000033c00c
noncomputable def c2390tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c2390tllll c2390tlllr
noncomputable def c2390tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cff030330cccc333c0c33033cc0c0f030fc0c
noncomputable def c2390tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccccf0330f0ccfc333ff0c0fc333f0c3fc30c0cc
noncomputable def c2390tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2390tllrl c2390tllrr
noncomputable def c2390tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3084) c2390tlll c2390tllr
noncomputable def c2390tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff30cfccf3f30ffccf0f30f3cc3f333fccc30f33f3cc
noncomputable def c2390tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f133cc7cf31003c4c331f00c4cc31f30c7c331
noncomputable def c2390tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2390tlrll c2390tlrlr
noncomputable def c2390tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03df3fc4c03df00f7c3f1333c7ccf130fc4cff1
noncomputable def c2390tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3df0cf4f33dfccf7fc3d330f7cc3d3f0f4c33d
noncomputable def c2390tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2390tlrrl c2390tlrrr
noncomputable def c2390tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2390tlrl c2390tlrr
noncomputable def c2390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c2390tll c2390tlr
noncomputable def c2390trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f730fd3c3f7f0fd303f7c0fd3fcf7ff3d003f430fd
noncomputable def c2390trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fd30ff7c3fd3cff4fcfdf33f43cfdcf3f7fcfd
noncomputable def c2390trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2390trlll c2390trllr
noncomputable def c2390trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf23c3cbf0f20f3c830f2f3ff4fffdffff730f2
noncomputable def c2390trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff2fcfc83ff2cffcb33f2ff3c803f20cfc8f3f2
noncomputable def c2390trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2390trlrl c2390trlrr
noncomputable def c2390trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2390trll c2390trlr
noncomputable def c2390trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cf3f33ffccf30f3ff0cf3333cc0cff033cf0cff333
noncomputable def c2390trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0c03f300f3c03f3ff3ff3cf33f3fcfcffff3
noncomputable def c2390trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c2390trrll c2390trrlr
noncomputable def c2390trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f3cc3ff30f0fc3c330fcf03cfc0fff03f330f
noncomputable def c2390trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcfccf3ff3cfcff3f3ccfffc3f30cffc33ffccf
noncomputable def c2390trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65295) c2390trrrl c2390trrrr
noncomputable def c2390trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c2390trrl c2390trrr
noncomputable def c2390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c2390trl c2390trr
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c2390t⟩
theorem c2390tllll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tllll.values = true := by
  decide +kernel
theorem c2390tlllr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlllr.values = true := by
  decide +kernel
theorem c2390tlll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c2390tllll c2390tlllr (by decide +kernel) c2390tllll_closed c2390tlllr_closed
theorem c2390tllrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tllrl.values = true := by
  decide +kernel
theorem c2390tllrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tllrr.values = true := by
  decide +kernel
theorem c2390tllr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2390tllrl c2390tllrr (by decide +kernel) c2390tllrl_closed c2390tllrr_closed
theorem c2390tll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3084) c2390tlll c2390tllr (by decide +kernel) c2390tlll_closed c2390tllr_closed
theorem c2390tlrll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrll.values = true := by
  decide +kernel
theorem c2390tlrlr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrlr.values = true := by
  decide +kernel
theorem c2390tlrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2390tlrll c2390tlrlr (by decide +kernel) c2390tlrll_closed c2390tlrlr_closed
theorem c2390tlrrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrrl.values = true := by
  decide +kernel
theorem c2390tlrrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrrr.values = true := by
  decide +kernel
theorem c2390tlrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2390tlrrl c2390tlrrr (by decide +kernel) c2390tlrrl_closed c2390tlrrr_closed
theorem c2390tlr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2390tlrl c2390tlrr (by decide +kernel) c2390tlrl_closed c2390tlrr_closed
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c2390tll c2390tlr (by decide +kernel) c2390tll_closed c2390tlr_closed
theorem c2390trlll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trlll.values = true := by
  decide +kernel
theorem c2390trllr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trllr.values = true := by
  decide +kernel
theorem c2390trll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2390trlll c2390trllr (by decide +kernel) c2390trlll_closed c2390trllr_closed
theorem c2390trlrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trlrl.values = true := by
  decide +kernel
theorem c2390trlrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trlrr.values = true := by
  decide +kernel
theorem c2390trlr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2390trlrl c2390trlrr (by decide +kernel) c2390trlrl_closed c2390trlrr_closed
theorem c2390trl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2390trll c2390trlr (by decide +kernel) c2390trll_closed c2390trlr_closed
theorem c2390trrll_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrll.values = true := by
  decide +kernel
theorem c2390trrlr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrlr.values = true := by
  decide +kernel
theorem c2390trrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c2390trrll c2390trrlr (by decide +kernel) c2390trrll_closed c2390trrlr_closed
theorem c2390trrrl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrrl.values = true := by
  decide +kernel
theorem c2390trrrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrrr.values = true := by
  decide +kernel
theorem c2390trrr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65295) c2390trrrl c2390trrrr (by decide +kernel) c2390trrrl_closed c2390trrrr_closed
theorem c2390trr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c2390trrl c2390trrr (by decide +kernel) c2390trrl_closed c2390trrr_closed
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c2390trl c2390trr (by decide +kernel) c2390trl_closed c2390trr_closed
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 3586039357
noncomputable def c2391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffccfcf300fcc0ff3033cc000c0f0ccfc330f3cc
noncomputable def c2391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf4f33dfccf7f03df00c40f31003c4333d
noncomputable def c2391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c2391tll c2391tlr
noncomputable def c2391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc0cf200fc8f0f23fcf7ff3d0c3f7f0f2
noncomputable def c2391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03cfff3fffcff3f3fc3cc33f33cfcc3ff3
noncomputable def c2391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c2391trl c2391trr
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2391t⟩
theorem c2391tll_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tll.values = true := by
  decide +kernel
theorem c2391tlr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tlr.values = true := by
  decide +kernel
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c2391tll c2391tlr (by decide +kernel) c2391tll_closed c2391tlr_closed
theorem c2391trl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391trl.values = true := by
  decide +kernel
theorem c2391trr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391trr.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c2391trl c2391trr (by decide +kernel) c2391trl_closed c2391trr_closed
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 3586039397
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f703100c0cccf3300f1
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3fff2f3c83f23fcbc33
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 3586039537
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccff3f0fc0cff3c0fcfffc0c0fc3c3f33ff003fc03ff03cfc000300cfc333f0fcfc0fff0
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f7c03d3c0f40ff1f00c400f1300f7fffccfff0fffcf3ff3f3fc03ff0cffc0fff0c031
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cb30f23c3cbfffdcfff4fffd0c3cbcffd03ff4cffdf0ff7c0fd0c3f4c3fd0cff43ffd
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcfcff3cffcffcf3f33cf3cf3c3fcf3c33cf00fcc33ff03303fcb3033cc03c33cf
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 3586039597
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4cf203f70fd33f40f1c3c7cfc00c0cfcc0c7c3d
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f0f3f3cfffcbc330fcb3f23fc8c0f
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 3845239237
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f033b0ce3fc83f2cfcbff2f3f70f133f4c3100c000c03c7032
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 3845239277
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0cec338ff20fcb3f2ffc803233f7cfd03c40300030c31c3c7032
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 3845239377
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0cec338ff20fcb3f2ffc803233f7cfd03c40300030c31c3c7032
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 3845239437
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f4c3100c0c3000f00f1
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f033b0ce303cff2c0c83f2cfcbff2
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 3845239457
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f033b0ce3fc83f2cfcbff2f3f70f133f4c3100c003c03c7032
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 3845239477
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f133f7cfd30c7c3100c003cc0f00f1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc338ccef33bff20fcb3f23fc80ce
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 3845239537
noncomputable def c2401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f3ff000f00fc0fc33f000c00f0c3c0ff0
noncomputable def c2401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4ff1ffc4cfdc3c43f1cff0c3103c73f1
noncomputable def c2401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2401tll c2401tlr
noncomputable def c2401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338ff2ffcb00ec0c83f2cff4ffdfff73f2
noncomputable def c2401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ffce0f3b3ce3f3bc0f
noncomputable def c2401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2401trl c2401trr
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tll_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tll.values = true := by
  decide +kernel
theorem c2401tlr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tlr.values = true := by
  decide +kernel
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2401tll c2401tlr (by decide +kernel) c2401tll_closed c2401tlr_closed
theorem c2401trl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trl.values = true := by
  decide +kernel
theorem c2401trr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trr.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2401trl c2401trr (by decide +kernel) c2401trl_closed c2401trr_closed
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 3845239557
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f033b0ce3fc83f2cfcbff2f3f70f133f4c3100c003c03c7032
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 3912439217
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdc0cb0fd00f40fd33f70f133c4c3100c303003c7cf1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f3f3bfce300f0ce0f3bff2cfc8ff2033b3ce
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 4552439217
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f40f100c3c3030c70f1
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0ce30cfff20fcb3f23fc80ce
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 3851639217
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c0cec33bff2cfc8ff2003b032f3f4032c3c403030c40f133f43f2
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 3854839217
noncomputable def c2406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f0ce003fff2cfc8ff2033b032f3f4032c3c403030c40f133f43f2
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2406t⟩
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  decide +kernel
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 3989239217
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f4fcfdfc0f430fd0f3f73031003c7f330000c0f330f00c7303d
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf003fc00cf00ffc3c803f2f00cbc0f23c3cbc0ce
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 4053239217
noncomputable def c2408t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30f3c00cf00f00fcbc032f03cbc0ce0f3f7303d0c3f73031000c0f330003c73cfd
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2408t⟩
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  decide +kernel
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 4117239217
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfdf00c830fdcc3f43cfd003c700f1000c0f330cc0c7303d
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3fc0033c00cf00ff0338000300fcb03f2f0fcb0003
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 4309239217
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3cf0033c03c03f2f00cbc0f2f03383cfdcc0f430fd003c400303ccc330310c0f73cfd
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 4437239217
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfdcf3f4ccfd0c3f40cfdf33f73031003c73330000c033303ccc3303d
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330f3cc3cf00f0c03f300f0cc3cc0cef033bc0f2f00c8c0f200fc8f003
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 4565239217
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0f3f7303d0c3f4f0fdfccc33031000c3f0303ccc000f1
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf0333c03ff00ff03c803f23f3f7fcfdf00cbc0ce
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 4757239217
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f430fd0f3f73cfdcc0c400f1000c0f330fccc3303d
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30ffc0ccf00f3cc3fc0cef00cbc0f200fc8f033
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 4949239217
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3cf0333c03c03f2f00cbc0f2f03383cfd0c3f730fd003c400303ccc33031cc0f73cfd
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 5077239217
noncomputable def c2415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f330cc0c43330000c03030cc0c33330
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f4ccfdf33f430fd003f4c0fdf03f40cfd
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2415tll c2415tlr
noncomputable def c2415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0338c00e3033bc0f2300cbc032303c803f2
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cf30f0c33c330f0c03f300f3c03f330f
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2415t⟩
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tll.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlr.values = true := by
  decide +kernel
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trl.values = true := by
  decide +kernel
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 3867639217
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeb4000038200000194e08003b9918b9000ec8c62e4003c6318b9000e000d654eb980058b90000000060168380002810000000ca04003c5cc8b9
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7580b174e01d6000103c000463171e01d602ba688003962e62e00011731c78000399171e0000c8b8e08000462e3823ad00015c78000323171e
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60351362) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46316462e644058962e8b9800140018000), (unpackWindows 4 3 5 0x1d675a00038000), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60351362) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 3934839217
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c3103c70f1c3c03f000c303003c33f0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8ffdfff703230f4cfdcfc4ff1ffc7cfd
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce300c3cecf38fcec0380cecfc8ff2ffcb0ce
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0ffc0fc0f0c0f3033c0c30f
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 4574839217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff7032cff7cfd0ff4ffdc3c4c3103c4cf000c3c30f3c0cfd
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffccf3333ccfc0ff0cf0ce30cf00e3fcbff20338333
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 3877239237
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c4cccf33300c00c30303030c31
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0f0ffb3fe3ffbff203fb3f2c0c83f23fcb0fe
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
