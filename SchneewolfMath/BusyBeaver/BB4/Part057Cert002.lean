import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def c341M : Machine 4 := unpackMachine4 22823997207
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f40f1f3c43f1f0c433100003c000c7f31
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020ff4ffd03f4cfdf3f7ffd
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcccfef3f8ffef0f8f3e3f0bfc230fbf3e
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3cfff3f30ffc3f0cfccff
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 21803093207
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3f30fbf02f308f3ef0080cd3008031000030003c4f02
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 22187109207
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcf3ef308c3e000cf02f008302033400000c40f1300bf02
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 22827109207
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c02f0083020cc40f100000c000c40cd
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcf3e330bcc230f8033
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 22187117207
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3f3cfbcc230f83033c08c02f0080f100000310337f02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 22827117207
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020334c02f00833100000c000c40f1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcf3e330bcc230f8333
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 21803173207
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020cc40f100003c000c40fd
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcc3ef308fc2ff08f3e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 22187189207
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c080fd000003103c4c02
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcf3e0f0bfc230f8303
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 22827189207
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f023308c02f008f020cc40f100000c000c40fd
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f30f8f3e0f08fc2ff08333
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 22187197207
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08c02f0080f1000030000c40fd
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fcf3ef30bfc230f83c3
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 22827197207
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08c02f008f020cc40f100003c000c40fd
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f30f8f3ef308fc2ff083f3
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 21870301207
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00830cd0f33400f13f0c4f33100c34f031f33000031f0c000000f0003cc00f03000c31
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfc0c3f3f0fc003f3f00cf3033c0fc3c3eff308303efcc083c02ff0083302fc308f003
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 21870381207
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7c3103c4031000300030c43f1
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc03f30ffc3f33f8ffe300bc0230fbc03
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21870397207
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3002fc00830fd0cff43ffd3c0c400f100003c000000c40ff1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff000fcf03f0cff83ffe3c00cf0ff
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 21934245207
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ffc3e3008c3ef00f0f133c7031000003103c7cf1
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 22190245247
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff00c03f30fbcf1300bc3ec3c703103c7c0c0000c0c00c4cf1
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 22190245267
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0300fc0033008c3e300c0f10008c0c000000c00c7002
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 22190245327
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c3ef00c031000000c30300f1
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 22190245367
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0300fc00300f8c3e300c0f10008c0c000000c00c4c02
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 22190245387
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f10000c0c00c4c02
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 22190245527
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833103c4c023cf00fc00003c030f0031
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff30ffc300ffc033f08c3e3cfbf03
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 22382293207
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f00fcc3ffc0cf3ef00fcc33c080cd3008031000030003c4c3e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 22382373207
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc20cc40f100003c000c40fd
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cffcc33cfbc03fc0ffc3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 22510301207
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3300ffc0d3008c3e03c400d0003c0000c4c0d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22510309207
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3300ffc3e00f8c3e30ccc0df0340310003c0003c4c02
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 22510317207
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0d3c0340c0d003c7f0c0000c4000dfcc03fc000cc03f0000000030000f00030c0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f000fc303f00ccc0c333f0ccf333000cc303e0f0f830023cc3400cd0f008f033
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 22510381207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f10003c0000c4c3d
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc03ff0ffcff33f8ffefff4c0230fbc33
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 22510389207
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd00ff4033d003c4f03d03cf433c00ff0030c000003f0000f3000031
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc3cff03ccc003f3c0fc03fe3c0cc303e033080fc20c3f80333
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 22830245227
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc3300fcc3ef3c4c02f0fb0f1c0c40f1f330000c030ccc00c4cf1
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 22830245327
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfff3f0ccc3e3cfbf33300803103c4ccc000030c3f30f02
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22830245367
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc203c4c020c08fcc00c4ccc00000c00f30331
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff3ccff3ffcfc33fcccf3e30f833e00cccf3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 22830245387
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccf3ef0cfcf33c080f13008fcc0000ccc00c4c3e
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 22830245527
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0833103c4c020ff0ffc00003c033f0031
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff300ffc333f08c3e3cfbf33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 23022293207
noncomputable def c374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc03f33ffcf3f0cff33ffccc3e3008f0203c40000c000310f34f3e
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  decide +kernel
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23022373207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc20cc40f100003c000c43fd
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff00fc33f33ffcf33cfbc33fccfff3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 22580645387
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc03f3cf8c3ef0fbf3e30080f133c4ccc00000cc00c4f02
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21812709427
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f3c03f00310303cc00003c00fc00c3c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc3e3cf803f3c08cc23034f0d300803e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 21812717427
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0d3008c3e03f00310003c0030f00f1
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 21812789427
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3e3cf80fe3c08cc230f4f3d3008fc2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 22580645567
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f0203c4cf13fc4ffc00c40fc00003c033f0331
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f0ffbffe0cccf3efcf8c3e0f08fc2f0fbcfe
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 22587045207
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8c020f08cf1000003103c4ff1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffe0ccc3fe03f8cfef3f8ffe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 23172645247
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c400c000300000c7c02
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 23172645287
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f0c0c03f03380c230380033008c3103c400c000300000c7c02
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 23172645327
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c400c000300000c7c02
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 23172645447
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f03380c230383033008c3103c403c000300000c7c02
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 23172645527
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1300833100c4c313cc70c000f33000003000030033c
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033830330ffcc230380c23c0bf023308f0e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 23175845207
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308c023c080c2ccc40f10000031c0c70f1
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 23182245207
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030830020030b00c2003c700f1000000031c00c4c0f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f0cc0f3303000ff0303cc038c00300c0cc303
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 23188645287
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e000c30303c4c02000000c00c40c2
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 23188645447
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f1300bc0200c4c31000030000f0f31
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0c03f30fcf0e030bcc230380ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 23188645487
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0203080f1c3c4c0200c7031000003cc0f3331
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcf0300ff03f300c3033308c0e3c3b303
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23204661207
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34c0203c70f13034031c0c7f000003c00f303331
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f3c0c03fc0fcf3e0c0ccc2030b0c230fb303
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 23204669207
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300b3023c370f13037002ccc4031c0c7f000003c00f3000f1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0fcf3e300ccc2030b0c230f8303
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 23204677207
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf023c34c0230370f1003430d0cc4031c0c7f000003c00f3000f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33fc30cf03030c03f0c0c003c00cc3ec308cc23cfb303
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 23204701207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fcc020308c3e03c400d0003c0000c4c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23204709207
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f000c30300f8c020308c3e30340f10037c000000c0000c4002
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23204717207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c230f830303c4c0d0003c0000c4c02
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23204733207
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c230f830303c4c3d0003c0000c4c02
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23207853207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4c0df034c31000300000c7c31
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c0c03f30fccfe0308c3e03fbcfe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23207933207
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f7c3d300bc310003c0000c40f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffcfe30f80fe33f8303
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23214245207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f000ffc03f3c00c303e033f80303003083002cc00bc031000000031003c4f0c2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23758261207
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330dc0c34c30d3003700f1303c4030dc00c4f0c0000c430c0000033000cc30000f1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003f0cccf033330ccf3333300cc300ecc03b00c20c00800c2303080333
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 23780661207
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0d30340f1c3c430dc0c7cc000c7f000003c003303331
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fccccf33c0fcc3e3cfb0c23c080c23308333
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23790261207
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3002003c4f00d00c34003100003f0000c303c031
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00ccc003ff00fc0cfe00308f0c20c0f8f033
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23745477267
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3303cc03030f000000c00f003f00
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b30d3c34c0dc0c400dc03430d
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cf0c2cc08f020308cc2
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cff0f3ccccf3303cc03f
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23745477287
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02cc34f0dc037031003430d3c33cc03030f000000c003300031
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fc0f3c3cf03fcccf0330ccccc2030b0c200ccf33
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 23745477487
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ccc303f0c00c0f3f000000003000cc00030c0
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c34030dc0c37c00dc00c4000dc0034f00d
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cf0033f00cfc0c20c00800c2c03080033
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ffc0f3000fc00f3c0ccfc3333cccf00f3
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 23758341207
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc008f0023ccf7c03d00cf7f33d0c3c40031cc0c430c0000033000fc303f0f1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fc003f3cccff333c00ffc0cef00cff00ef0308f00e003380333
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23790341207
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3df0f433d00c7c310003c003300cf1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33300fcc3f33fbcfe030bc3e03fbc33
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 23745557267
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc33333ccc3330080c2f0cc33d30f7c3df030000f000cc000c7002
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23745557287
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303d3c0f40031f00f4303dfc00030c00000330003c000f00c
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff03300ccc30f3f00cf303300cf4300200308f033
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23745557327
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f30080c20ccfc0c00c400c0000cc0303033d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 23745557487
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc03ff0ccc020308333f0f403130f4cc00003c00f0f033d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 23745557527
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3cfcf03c00000cc03f00cfc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33333ccff30308cc20cf4c023c08fc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23745597267
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf40313030f0c30f7cc03f03f000003c003303fc0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03fcf3330cc33303cf0c20f08f02300b302030b3c2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 23745597287
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d00cf4330c000c4c03dcc030f00c0000330000c303f00c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3000ff30f33c3cff0f300cccc0f300308c033f00cc30f3
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 23745597427
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc030f0f3c3303cc00003c00fc00fc0
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33303cc03f3c080c20cf4f3d30083c2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23812645247
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c430ccc30031c30000c0003000cc0300c
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020308c02f008f0203c4cf10cc4f31fcc7cf1
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0ccc0cec338ccef038f0e330bcc2303bf0e
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f3ccff3300ffc3f
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23812645287
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c430f1c00c430313c0c4c00cf0030000c00003c000c00300031
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00efc03b00c23030bc0c23c00bf0023c3c7f0f10c00800c2
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccff0ce000cf00330c33b30cec0338c0cef0338f0ce
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0ff003f0c0ff303f3cccff333f0ccc3333ccccc003f
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 23812645447
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bc023c0bf0233c7cf1f0c4f31fcc4c02
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c420tll c420tlr
noncomputable def c420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccccef338333fc380ce330bcc2f03b0ce
noncomputable def c420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3ffccc03fc0ffc3f
noncomputable def c420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c420trl c420trr
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420trl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trl.values = true := by
  decide +kernel
theorem c420trr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420trr.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c420trl c420trr (by decide +kernel) c420trl_closed c420trr_closed
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 23812645487
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fc0333000ff30ce3c03830cecc0cff0020c3c43002000c40000f0000c03c3c0c400c2
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 23815853207
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10cc7331c3c403100003000303031
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c30b30d003700d0c34c02
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c338ccef33bf0e303bc0e3c380ce
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3ccff3300fc33f
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 23815893207
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18534c08002800050a8ea20000c0800b19b4c35002ce6d30d4000014d3024c7400022a4004814d89900138536264000000228100000000400000369895800014c48a0531d36988a9
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1266d1b1c004b9b46c74c740019b1c000000a69700014c29a5d31d368e6c7026347369aa3a8b9b4762026203369a8002b69854a0262002b4d8098d30ad368ea266d1d8800029a6483
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57203494) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6d30e6d0cda368ea39b85340a680cda61400280030000), (unpackWindows 4 3 5 0x4c7404c40048000), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57203494) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 23815933207
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c7331c3c4cc00000c003c00031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c30b33d00f703d0cf4c02
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c338ccef33bf0e303bc0e3c380ce
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3ccff3300fc33f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 23815973207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd45c0336345d1d00cd8d1002c66d32d531d00008a94c74da662a400b51b4cb500120536265d1d0000899d4740002264000000228100000000400000369995800014cc8a04004e54d899
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98d32ad368ba266d34da3a88006d360000da36c9a2e88006d360262002b4d8000014d30200019534c0b51d368d8d1d45cda36345d1d368d8d18ea20000c08002800050a
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3649917737169) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa69920c000000a6978ba2da369aa3a880cda6a0262da369aa3a8b68da6a026203369aa3a899b47668ea346d1d9a3a8b68da3a8ba346d34da3a8d1b4d36000ada6552a2e880cda6a
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d1d51b46c7d47546d1b1f51751b46c7d47466d1b1c004d1b46c74c7546d1b1f51719b46c74c7466d1b1f51d00066c74c740019b1dd1d00066c7001266d1b1dd1d19b46c7
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87205527) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2450440015158) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda668da19b46d1b95340a680cda65400280030000), (unpackWindows 9 3 5 0x6a3a747498ea3a8c5d10263a8b80048000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3649917737169) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87205527) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2450440015158) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 23822245207
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f0020030bc0c20c3c7f0f1000000031cc0c43002
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc003fc00fc303f00cccf3330033bc0cef00cff333
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 23828645227
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c4c3133c730000030000c00c0c
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033833300ffc0e3c0bf02030bf0e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 23828645247
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020030830f10f3c43002000c4c03100000300c0f030c331
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0333000fcc03fcf308f00ecc3080cc20f308f30e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 23828645267
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313c33f0c00c7c0c0000300303030c
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c08c0233c7cf1c00bc02
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccccef33bf0ec30bcc2f0380ce
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0cccf33fcccc3f
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 23828645327
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c2f03833300c4cf1000000c3030c02
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 23828645367
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00ef03833333c4c020000c0c00c40c2
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 23828645387
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030bc0e0ccccf10000c0c00c4c02
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 23828645447
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0233c7c31fcc7cf1fcf033c3cf0c3c0000300f0f0031
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc33300ffc3f333bf0e033bcc2fc080c2f03bcce
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 23828645467
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc33300fff0e030bc0e0338f02300bc0200c40000c00c3c33c7f02
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 23828645527
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833133c4ff13cf00fc00003c030f0031
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffce0ccc03ff03bf0e0308cc23f0bcce
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 23828645567
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33300fff0e030bc0e0338cf13008c3c000030000c4f02
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 23828645587
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08ff130080310000c3c3cf0cf1
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33300ffcce0f0bc0efc3bfce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 23844701207
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f30080c2f0f800d30340310003c0033c7c0d
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 23844733207
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33300fcc02030bc3e33c4c3d0003c0000c7c3d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23847853207
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c4c0df034c31000300000c7c31
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccc03f30fccfe030bc3e03fbcfe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 23847933207
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f7c3d300bc310003c0000c4cf1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffcfef0f80fe33f8333
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23854245207
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc3333fbcfe0ccfc3ef0080c233c400000c7c3130080fe
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 23860645227
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4300230cc40031300c430f10c330c00c30c3300c0000030000c33003ccc
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f3ccf80333300fc3cc2cf30b30c20030830c203308f03e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 23860645287
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f0ccfc3efcf803f0308c023c080310000ccc33c4cc2
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23860645327
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f030bc3efcf8cf13008ccc000030c00c4f02
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 23860645367
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fc33e330bc3efcf8f0233c4c0200c40000300ccc0cc40c2
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 23860645387
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ff0fbf3e0cccc023c080310000ccc33c40c2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 23860645467
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030bc3e0ccccf10000cfc00c4c02
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 23860645487
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e3308fc23c08ff130080c20cc4ffc00c4cfc00003c00ff0cf1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc33ffcffcff00ffffe0ccc3fe33fbcfe3ffbc3f
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 23860645527
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300833133c4ff10ff0ffc00003c033f0031
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc03ff0fbf3e0308cc23f0bcfe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 23860645567
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08cf13fc4c023ff003100003c033f0331
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc03ffcfbcfe3308fc2f0f83fe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23860645587
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ccc03ff3f83c2f0fbffe3008cf13fc4ffc0000cfc00c40c2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 23940645247
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c430ccc30031c30000c0003000cc0300c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308f02fc080c203c4c020cc4f31fcc7c02
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef308c0e3c38cce
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23940645447
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c433cccf0031c30003c0003000cc0303c
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308f02fc080c233c4c02f0c4f31fcc7c02
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfcce0ccf333033b0cef30bc0efc38cce
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fc0fcc3f33cfcf300ffc3f
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 23943853207
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34331ccc403100003000303031
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30b0c23308f020c3730d30080c2
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c455tll c455tlr
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3f00ff03f0cfccf33ccff330ccf0ce333bccecccfcf3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 23943893207
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f333833333cf00d30080310000c0000340c2
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 23943933207
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30b0c23308f02ccf4c02030b03dc0c403d33000003000f0000c433d
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3f00ff03f0cfccf33ccff330ccf0ce333bccecccfcf3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23943973207
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0f433dccf403100000c03300331
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00ffc3f0cfc3330308cc23338cf3
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 23956645227
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f0200c4000030030c0cc4cc2
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 23956645247
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff0fc3333038cce33cc0f1300830c000000c00c40c2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23956645267
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c2000030c00c4cce
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 23956645287
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f02030803100003000c30c02
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0ccc0f333ccc3f
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 23956645327
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000030c3008cce
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 23956645347
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000030c3008cce
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 23956645367
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38c0e3c0800230080c2fc3030c3c30c0c000000cf030031
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcffcf3fccccf300ffc330ccc033333bcce30ccf33
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 23956645387
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bcce3c080c2033bf0c00c430c00003003c30c02
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcffcf300fcc3f3ccff3330cfc330ccccf3
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 23956645447
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf02300bc0233c7c31fcc7cf1fcf033c3cf0c3c0000300f0f0031
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccf300ffc3ff3380ce333bc0e030bcc2fc38333
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 23956645467
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfff3f00fc33333cfc3f3308f020308031000033c3008cce
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23956645487
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c2000033c00c4cce
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 23956645527
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f0200c4000030033c0cc4cc2
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 23956645547
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc03ff0fc3333c38cce33cc0c23008f0200c400000f033c03c4c0e
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 23956645567
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf020308031000033c3008cce
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 23956645587
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f02030803100003000cf0c02
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfc03f0ccc0f333ccc3f
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 23959893207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3f0ccccf300fcf02030830d00000313008cce
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 23959973207
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f0cfccf3333833300fc0c23008f020cc400003000310cf4cc2
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 23972645267
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f0cccc33f0cccf333f8c0203080310003c0cc00bcfe
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 23972645327
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f33f833333cc0313008c0c000000cf0300c2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23972645447
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc33333fbcfe33cc0c2300bc0200c400030f3c3cf0c40fe
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 23972645467
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f0ccccfef3f8cf30308c02f00bc3c0000c3c00c40fe
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 23972645527
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c080313ff3ffc0cc4cfcf3f3c3c00003c0fcf03fc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f00ffc3ffcfc33333cccfe3308fc23ff8ff3
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 23975853207
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023037c0d3008c31000300000c7c31
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33303f8cfef3f8cf3
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 23975933207
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff0fc33333fbcfe33cfc3d30080310003c0030f40c2
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 23988645227
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f33f833333cc03130080cc000000c0f300c2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 23988645267
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc203f8f020308cc200c433100003c00f30c02
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3f33ccff30ff8ffe0ccc03f
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 23988645287
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83c233f8c0200003cc00c40c2
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f33ccff300fc0ff
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 23988645327
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f02030803100003000f30c02
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc03f0ccccf33fcfc3f
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 23988645347
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80c23308fc20cc4c0200003cc00c4f02
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fc03f0ccccf33fcfc3f
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 23988645367
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310f30fccff30ccc00000c00333ccc
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e3f0833e3cf80c230083023c08cc2
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc033f3f8ffefff8c33
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fc03ff3ccff3ffcfc3f
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 23988645387
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff00fccf33fcfc3f3ff80c233f803100003cc3008333
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 23988645467
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33333cc03f30080c200003fc00c4cfe
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 23988645487
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83fe0308cc23f0833130083fc00003c000c4f02
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff00ffc3f0ccccf33fcc33f
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 23988645527
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020308cc200c433100003c00ff0c02
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff3fcc03f3ff833333cfc3f
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 23988645547
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcc33333cc03f33f8c02030803100003fc0fc4ffe
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 23988645567
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3fcc33333cc03f33f80c20f0803100003fc3008ffe
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 23988645587
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83fe0308cc23f0833130083fc00003c000c4f02
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc03ff0fc3f30ccccf33fcc33f
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 23991893207
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f0203083cd000030000c4c02
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc03f0ccccf33fcfc3f
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 23991973207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020308cc20cc43fd00003c000c4c02
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff3fcc03f3ff833333cfc3f
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 24132645227
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c020cc403130c4f3100300c0c3003000003000cc0030c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f033833330ffcc230380c23c0bf023308f0e
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 24132645247
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008f3130c433103c400c0c333000003000c300031
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f0ccc03f30fcc0e3c38cc2fc080c2f3080ce
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 24132645267
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080f130c4f31000800c0c333000003000c300031
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f00cc33300fcc0e3c380c23c0bf02f3080ce
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part057
