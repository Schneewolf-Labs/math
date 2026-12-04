import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2341M : Machine 4 := unpackMachine4 14657916477
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0fdcffc0300c0f03033f0ccfc33c30000c33030cfcc03ff0
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c0f3f03c0c33c303f0ccf320000cc03203ff4cffd330c80c03
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 2) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 709116477
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c03b0fdc0c83f3c3c7ccc03c4c0c00c0c3033300fd
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 712316477
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf00ec3f70320fcf0f100c40f1333003030c0c0cf3300fd
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 715516477
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf00e00cb0320fcc0fd03c70f1333003030c0c0cf3330fd
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 718716477
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033c0cb00e0fcc0fd03c70f1333003030c0c0cf3330fd
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 741116477
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c0fb0fdc0c83f3c3c7ccc03c4c0c00c0c3033300fd
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 760316477
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f3300f1c3c7c0c00c0c303030ccc
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03e03f70fdc0c83f3
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 763516477
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03ec0c8cf2f3c83f3
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 766716477
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3300f1c3c7c0c00c0c303030ccc
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3c0cb03e33cc3f3
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 5889916477
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3030c3100c0c30f0c00f1
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf3fcc00f00cc3f3cfcc0cf
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 18689916477
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f703203f70fd33f7c3103c7c3000c0c3030330f1
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 837116477
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccec0c8cce0fcf0fdc3c40fd303003030c300c03c4032
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 840316477
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3f038ccef33bcf3
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 843516477
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccec038cce0fcc03203f70fd03c403030c0c0cc3c7032
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 853116477
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccccec0c80f2c3cbcce
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 859516477
noncomputable def c2356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c2356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd003f4c0fd033f43c0cccfc33ff00c03000f1
noncomputable def c2356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2356tll c2356tlr
noncomputable def c2356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38cf3203038030e030c8cc3233ff40032300c8c332
noncomputable def c2356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff33ff3803f30cfccfcce0c338f0ce0f338f3ce
noncomputable def c2356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2356trl c2356trr
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2356t⟩
theorem c2356tll_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tll.values = true := by
  decide +kernel
theorem c2356tlr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tlr.values = true := by
  decide +kernel
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2356tll c2356tlr (by decide +kernel) c2356tll_closed c2356tlr_closed
theorem c2356trl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356trl.values = true := by
  decide +kernel
theorem c2356trr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356trr.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2356trl c2356trr (by decide +kernel) c2356trl_closed c2356trr_closed
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 869116477
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f3fb03233f83f303f40f1c3c4c0c00c0c30f0330fd
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 885116477
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd03f303fcc003c43ff00c03033f0000c3303003fc033cc
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f303fcc0ffe33ff83ffe00ff8c3fe300c8c0fe3c3f833fe
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 891516477
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c0c8cf203f40f1c3c70fd3f30cccf330c0c00c0c30f033fcc
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33fbff2cfc8ff2c0f83fe
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 2177916477
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c0c83f33fcf0fdc3c40fd303003030c300c03c4032
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 3457916477
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030300f1
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 8577916477
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cff3333c3f3c0c80f2c3cb3f3
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 14977916477
noncomputable def c2363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcf0320fccff303f40f1c3c4c0c00c0c30f0330fd
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  decide +kernel
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 16257916477
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffffcccffcfcf0320fccff303f70f1f0f4c0c00c0c3003c70fd
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 1029116477
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce0cfccc0fd300c8000e003300fcc000c330300c03000f1
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 1032316477
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003f700fd03fc43fcc003c7003d0cf303ff00c03033f0000c3303003fc00fcc
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff30cfcc0ff300fcccfce303ccc3f330f38c0ce00f3b0ffdc0ff40ffd300c80fce
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 1035516477
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3505000399d45d13cd6fa40000003281ba2e39e51500eb8e794540150000e6740000e6d714ba3439e6b020a3800018000000000600a838000180000a00010300ed0e79ac0
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11a80073cab76a001cf2add740073d6603b4000e1391740073d66000a01cda8dda8000050e001c01cf4db5050000382001d3cd6fa4054000038246a0000143ae8d000384e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024086395881) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf201cc0018000), (unpackWindows 13 3 5 0x1daba34075ee8bbb5046a0003b5053ae845d002a00028000), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024086395881) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 1045116477
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8ba94d9542a2e000e550a8b814d9542a2e0529b2000036b86c02a2e0029b20a8ba94a6c8000adae10d000036af814000a3ae10d0002800040c00000000600a83800018000003abe0500000eb86c0
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a9b57a30150a6d6f8800280757a30020a6d70f9179294a536002001d70f80540075be245e400294d8054000038245e40001438054014dadd00015c34a040540003a9d0150a536b75179014a536
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdae075c29b500eaa5340a6a94a029400280018000), (unpackWindows 4 3 5 0x2a2e02a00028000), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 2) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 1054716477
noncomputable def c2369tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc00cf0ccfc33f30000c33030cf0c000f0
noncomputable def c2369tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f100fc43ccc0f03000cc0c3300fcc
noncomputable def c2369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2369tll c2369tlr
noncomputable def c2369trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33038c00e03038cf3233ff4c032330c8000e
noncomputable def c2369trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc0f330cfcc303300f380fce000cc3c33
noncomputable def c2369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c2369trl c2369trr
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2369t⟩
theorem c2369tll_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tll.values = true := by
  decide +kernel
theorem c2369tlr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tlr.values = true := by
  decide +kernel
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2369tll c2369tlr (by decide +kernel) c2369tll_closed c2369tlr_closed
theorem c2369trl_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369trl.values = true := by
  decide +kernel
theorem c2369trr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369trr.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c2369trl c2369trr (by decide +kernel) c2369trl_closed c2369trr_closed
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 2) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 1061116477
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe0cfccc0fd300c8c03e0c3300fcc000c330300c03000f1
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 2) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 1077116477
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c433cc03f303fcc03fc03ff0000c330300cfc0300c
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0ffe33ff833f3303f803fe303f40ffd300c8c3fe
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 1080316477
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ccfc33033cc3cf33f00c000c330300c030f0cc
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc7f0f10cfc400f10ff30ffccfff30f0f1
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbc0fd300cbfff103fc43ff13ffc4c0fd
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccc3fe303fbc0fe00ffbc3fe
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 1083516477
noncomputable def c2373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ccfc33033cc3cf33f00c000c330300c030f0cc
noncomputable def c2373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbc0fd300c800f10ff30ffccfff30c0fd
noncomputable def c2373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2373tll c2373tlr
noncomputable def c2373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc83ff23ffcbf3f2fc3c833f23cfc80ff2
noncomputable def c2373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccc3fe303fbc0fe00ffbc3fe
noncomputable def c2373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c2373trl c2373trr
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2373t⟩
theorem c2373tll_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tll.values = true := by
  decide +kernel
theorem c2373tlr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tlr.values = true := by
  decide +kernel
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2373tll c2373tlr (by decide +kernel) c2373tll_closed c2373tlr_closed
theorem c2373trl_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trl.values = true := by
  decide +kernel
theorem c2373trr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373trr.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c2373trl c2373trr (by decide +kernel) c2373trl_closed c2373trr_closed
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 2) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 1086716477
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff103f303fcc003c4300c000c3303003fc033cc
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ff833f303fccc3fe300c8c0fe00ff80ffe
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 1093116477
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd7a4a040000e6d795adaa01cecd0b6a8073b3485aa01cecd00000003281000b36bec92168000050cada000014320a3800018000000000600aa38000180000a0001430b680073b34
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85a001cdaaeb6800736ab000a01cdaaed5b000384e000136bd20cb6800736ab016c39b60f80550000382b4140000e0ad0b0e6dac1b414000e67405b0e6dac1b56c39b6b06d0b000384e
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817028509) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x739b5e39b40018000), (unpackWindows 13 3 5 0x5ab6b42c02dab6ac2d52dab5b4216816d0b41402a80028000), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817028509) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 1096316477
noncomputable def c2376tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf78075e6c7bde01d79b1ef7800de6c2bde01cf9b1ef78073e6c000a0001430002e633e240000000060396280001802a8e0000600af7800de6c
noncomputable def c2376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5781bb7f12bde06edfc40550003c9d2f2c01e7f15fcb0003ae57f2c0001a35fcb00039957f2c0000a040000003281000119a4a040000f31995
noncomputable def c2376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23504092780) c2376tll c2376tlr
noncomputable def c2376trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1efe0003b4e01783cc6d38002e7fb7f101540000e09efe0000b36015e3aedfc4af78ebb7f1015e39edfc4af78e7b7f17bde39edfc5ef78ebb7f1
noncomputable def c2376trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1783cff76defe0073ddb2bf801d776defe0075ddb2bf8003776defe000dddb2bf801e6df80006633483000a01e62acafe0073ddb
noncomputable def c2376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129766923094) c2376trl c2376trr
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023894001) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf3f00f201d731980731e6200340018000), (unpackWindows 10 3 5 0x1efe15fc0178fe59ef795ef015e02a80028000), c2376t⟩
theorem c2376tll_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tll.values = true := by
  decide +kernel
theorem c2376tlr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tlr.values = true := by
  decide +kernel
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23504092780) c2376tll c2376tlr (by decide +kernel) c2376tll_closed c2376tlr_closed
theorem c2376trl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376trl.values = true := by
  decide +kernel
theorem c2376trr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376trr.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129766923094) c2376trl c2376trr (by decide +kernel) c2376trl_closed c2376trr_closed
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023894001) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 1099516477
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd5f43ae6f279260003a9d01743ae6f240550003a9d0000f8a4a040000eaf895d498000ea765cb8075d642eae01d7592fab8075d64000a000143000000001802a8e00006024c38000180000b57c74900000003281
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x972401d72ccba90075cb3bea401d72cc00055f1483e5f4000e55b52e0003956000a01d5eac05d0eaf94697240001838ba90075e3ee4980000e0b52e0eb9bc901540000e0b5260000382bea4000183b57d0003956
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3950580046793) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x75abe23abc0018000), (unpackWindows 15 3 5 0x1a97397d6afa01752e5efab975797257d48ba9724cd49802a80028000), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3950580046793) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 1109116477
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43fcc003c40ff10fcc0300c000c330300ccc033cc
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333f3803f30cfccccce03ff4c03230338c3ce
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 1118716477
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f40cfd0cf303fcc000c330300c03000f1
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fccc03f30cfcccfce30338ccce30f383333
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 1125116477
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0ff333fcc003c730cc0cf30300c000c33030cc03333cc
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff3303f8c3fe33ff4c032300f8cffe
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 2) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 1141116477
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433cc0ff303ff0000c330300cfc0300c
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccffe0cfccc0fe303f40ffd300c8c3fe
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 1150716477
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fccc3fe300c8c0fe33ff8c0fd003c40ff10cf300030cc0c0300c0ff300ffd
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 1157116477
noncomputable def c2383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3330c0c00c0c3000300cc
noncomputable def c2383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fdc3f40f1cf30fccff330f1
noncomputable def c2383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2383tll c2383tlr
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcffcecf38fce0fcf0cec0380ceffc83f2cfc8ff200383ce
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2383t⟩
theorem c2383tll_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tll.values = true := by
  decide +kernel
theorem c2383tlr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tlr.values = true := by
  decide +kernel
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2383tll c2383tlr (by decide +kernel) c2383tll_closed c2383tlr_closed
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 1160316477
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c83fdcff40fdc3c403dc3f40313f33fcc333003030c0c0cf3300f1
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3cffce03cc3f3cf3b0ce0f3bff2cfc8ff2c038fce
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 1163516477
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83f2c3f70f103f4032ff33ccc3f30c0c00c0c3033300f1
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f30f380cec33800e3fcbff2c03b3ce
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1173116477
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc33ff0cc3c03f30cfcc33cf0cccc33c300ccc33030000c030300f0c00f30
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff3000f1ccf333ccc0cf303fcccfc33330c0fc333c0ccc0303c0c0cc3330cc
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc80ff2303c8c33233cc8ccf2300c8c3fd33ff40cfd003f4c0fd333f4cc32
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcccfce00fcf33f330f38c0ce33338c30e30038cc0e33c380fce
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 1182716477
noncomputable def c2387tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330ccf030330ccc0333ff00c0303c0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc8cf32300c8c3fd33ff4cc32303f73fcc003c73ccccfc3330ccccf30ccfd
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2387tll c2387tlr
noncomputable def c2387trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f380fce0333800ce30338ccce30c38c00e33038c3f2033c8ccf233fc8cf0e
noncomputable def c2387trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff30cfcc3f33cfccf33f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2387t⟩
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tll.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tlr.values = true := by
  decide +kernel
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387trl.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387trr.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 1189116477
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc80fd03c70f1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff83f3cfcc3fecffb03e3fcbff2c3f8ffe
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 1205116477
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc433cc0ff3000f103fc03ff0000c330300cfc0300c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff303ff8cffe0cfccc0fe03ff4c03203fc8c3fe
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 1211516477
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8cf203f40f1c3c70fd3f30cccf330c0c00c0c30f033fcc
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ffb03ec3f8ff20fcb3f2ffcb3fe
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 1214716477
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc0ffe303f8c3fe33ff8c032003c4c0fd0cf300030cc0c0300c0ff300ff2
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 11457916477
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4c0c03c70f1f3c0ff000c0c3033c3ff0
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff30ccb332cff4ffdc0c8f32
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 1038748477
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc30c70f000c3c3003c0c0c
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337032c03bff10fc73f13fc4ccd
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 542748477
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330030000c3003000380032300c8c00e0c3373031003c4300c000c0f0300c0c730cd
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 1182748477
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8c0f2ccc3430cdcc33400f1cc034300c000c0f030cc0c4330d
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc3033cc0cc0333303380cce333c8c00e00338ccce
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 1214748477
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc8c03e0cf343fcd300c800f10c334300c000c0f030cc0c730cd
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff333ff830f300ff8c3fe03ffb30f3
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 20485156477
noncomputable def c2397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3030ff0ffc000cf3c03f000c3c3033c33f0
noncomputable def c2397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13f33fcc3333ccc0f30c31
noncomputable def c2397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2397tll c2397tlr
noncomputable def c2397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bfcd00cb0320f373cdffc4ccdf334fcd
noncomputable def c2397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3ce033b0ce0f3b03f
noncomputable def c2397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2397trl c2397trr
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2397t⟩
theorem c2397tll_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tll.values = true := by
  decide +kernel
theorem c2397tlr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tlr.values = true := by
  decide +kernel
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2397tll c2397tlr (by decide +kernel) c2397tll_closed c2397tlr_closed
theorem c2397trl_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397trl.values = true := by
  decide +kernel
theorem c2397trr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397trr.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2397trl c2397trr (by decide +kernel) c2397trl_closed c2397trr_closed
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 20491556477
noncomputable def c2398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc4c31f330fccff300f1
noncomputable def c2398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2398tll c2398tlr
noncomputable def c2398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xeff34032c0cb3cd3337ccd0f34fcd
noncomputable def c2398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3ce033b0ce0f3b03f
noncomputable def c2398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2398trl c2398trr
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tll_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tll.values = true := by
  decide +kernel
theorem c2398tlr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tlr.values = true := by
  decide +kernel
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2398tll c2398tlr (by decide +kernel) c2398tll_closed c2398tlr_closed
theorem c2398trl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398trl.values = true := by
  decide +kernel
theorem c2398trr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398trr.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2398trl c2398trr (by decide +kernel) c2398trl_closed c2398trr_closed
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 20501156477
noncomputable def c2399tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ecb9c0000abb2e700a83800b9c0000abb59a80002dad66a0000165ae70005781766a0000b65d9a80002800040c000000006010728000180000a05d9a80057d9766a0
noncomputable def c2399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x165cca04a8380038152a0e0000a0400000032810000b5cca04002aecb44c000b6b2d130002d96b44c000a05ad130057816b44c015f65ad130054016b9d0
noncomputable def c2399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95205824) c2399tll c2399tlr
noncomputable def c2399trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaf45acbb2e015005dacb8af42ecbb2e2bd0002ecb80542ecbb2e01516b2ecb8002aecd83d01500000e080540173a1d00016b360540005973815000ab5cde84054000bb2e
noncomputable def c2399trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x20bb2d73c0085acb5cf0020bb596dc0085ad65b72a28002d73c05801765b7002165d96dd078000058f0150bb5acb80545ad6b2e002005d96dc05859765b7
noncomputable def c2399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22642387758) c2399trl c2399trr
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49076245) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b2ed6b2ec05dad65aecbb2d605ac0058000), (unpackWindows 5 3 5 0xaf0150541c0028000), c2399t⟩
theorem c2399tll_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tll.values = true := by
  decide +kernel
theorem c2399tlr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tlr.values = true := by
  decide +kernel
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95205824) c2399tll c2399tlr (by decide +kernel) c2399tll_closed c2399tlr_closed
theorem c2399trl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399trl.values = true := by
  decide +kernel
theorem c2399trr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399trr.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22642387758) c2399trl c2399trr (by decide +kernel) c2399trl_closed c2399trr_closed
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49076245) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 20504356477
noncomputable def c2400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c4c31f330fccff33c31
noncomputable def c2400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2400tll c2400tlr
noncomputable def c2400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdcfc4ff1ffc7ccd
noncomputable def c2400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc03b0cecf380ff
noncomputable def c2400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2400trl c2400trr
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tll_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tll.values = true := by
  decide +kernel
theorem c2400tlr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tlr.values = true := by
  decide +kernel
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2400tll c2400tlr (by decide +kernel) c2400tll_closed c2400tlr_closed
theorem c2400trl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400trl.values = true := by
  decide +kernel
theorem c2400trr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400trr.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2400trl c2400trr (by decide +kernel) c2400trl_closed c2400trr_closed
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 20507556477
noncomputable def c2401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc70f1f3c43f130c7c31f330fccff300f1
noncomputable def c2401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2401tll c2401tlr
noncomputable def c2401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbfcdc0c8c320f373cdffc4ccdf334fcd
noncomputable def c2401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3cefccb00ec33b03f
noncomputable def c2401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2401trl c2401trr
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2401t⟩
theorem c2401tll_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tll.values = true := by
  decide +kernel
theorem c2401tlr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tlr.values = true := by
  decide +kernel
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2401tll c2401tlr (by decide +kernel) c2401tll_closed c2401tlr_closed
theorem c2401trl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trl.values = true := by
  decide +kernel
theorem c2401trr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trr.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2401trl c2401trr (by decide +kernel) c2401trl_closed c2401trr_closed
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 20517156477
noncomputable def c2402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cf00fc33f003c30f000c0c30f0c0cf0
noncomputable def c2402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fcc3030cccf333fcc
noncomputable def c2402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2402tll c2402tlr
noncomputable def c2402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdc334ccd3fc7ff10337ccd
noncomputable def c2402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fc0fb0fecffb03f
noncomputable def c2402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2402trl c2402trr
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402tll_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tll.values = true := by
  decide +kernel
theorem c2402tlr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tlr.values = true := by
  decide +kernel
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2402tll c2402tlr (by decide +kernel) c2402tll_closed c2402tlr_closed
theorem c2402trl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trl.values = true := by
  decide +kernel
theorem c2402trr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402trr.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2402trl c2402trr (by decide +kernel) c2402trl_closed c2402trr_closed
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 20523556477
noncomputable def c2403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373f13fc7ff103c70f1ff30c31f0c43f1
noncomputable def c2403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2403tll c2403tlr
noncomputable def c2403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3eff370320f373cd3f34c32
noncomputable def c2403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffbffe33fbcfecffb03f
noncomputable def c2403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2403trl c2403trr
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403tll_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tll.values = true := by
  decide +kernel
theorem c2403tlr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tlr.values = true := by
  decide +kernel
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2403tll c2403tlr (by decide +kernel) c2403tll_closed c2403tlr_closed
theorem c2403trl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403trl.values = true := by
  decide +kernel
theorem c2403trr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403trr.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2403trl c2403trr (by decide +kernel) c2403trl_closed c2403trr_closed
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 20533156477
noncomputable def c2404tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c2404tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7fcc3333ccc3f30c31
noncomputable def c2404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2404tll c2404tlr
noncomputable def c2404trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccd3fc7ff133343cd
noncomputable def c2404trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0fb0fecff80ff
noncomputable def c2404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2404trl c2404trr
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2404t⟩
theorem c2404tll_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tll.values = true := by
  decide +kernel
theorem c2404tlr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tlr.values = true := by
  decide +kernel
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2404tll c2404tlr (by decide +kernel) c2404tll_closed c2404tlr_closed
theorem c2404trl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404trl.values = true := by
  decide +kernel
theorem c2404trr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404trr.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2404trl c2404trr (by decide +kernel) c2404trl_closed c2404trr_closed
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 20536356477
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7fcc3333ccc3f30c31
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccdcfc4ff1ffc7ccd
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0fb0fecff80ff
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 20539556477
noncomputable def c2406tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0fc3c003f030fc330f0000c0f0300c3c0f0f0
noncomputable def c2406tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc0cff03cfc3f3f003fc03ff0
noncomputable def c2406tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c2406tlll c2406tllr
noncomputable def c2406tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc400f103fc4ffcc0cf30f3cc0ff333031
noncomputable def c2406tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf34c3cd0cf37f0cd0c33730cd3c33403cd
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2406tlrl c2406tlrr
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2406tll c2406tlr
noncomputable def c2406trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f23ff37ffcd300c83fcdfcf340fcd33f373fcd
noncomputable def c2406trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fbfff2303fb3ff23cfcbf3f20ffc8fff2
noncomputable def c2406trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2406trll c2406trlr
noncomputable def c2406trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03fcc03ff0ff8cffef3ffbc03f
noncomputable def c2406trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c2406trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c2406trrl c2406trrr
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2406t⟩
theorem c2406tlll_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tlll.values = true := by
  decide +kernel
theorem c2406tllr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tllr.values = true := by
  decide +kernel
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c2406tlll c2406tllr (by decide +kernel) c2406tlll_closed c2406tllr_closed
theorem c2406tlrl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tlrl.values = true := by
  decide +kernel
theorem c2406tlrr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tlrr.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2406tlrl c2406tlrr (by decide +kernel) c2406tlrl_closed c2406tlrr_closed
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trll_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trll.values = true := by
  decide +kernel
theorem c2406trlr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trlr.values = true := by
  decide +kernel
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2406trll c2406trlr (by decide +kernel) c2406trll_closed c2406trlr_closed
theorem c2406trrl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trrl.values = true := by
  decide +kernel
theorem c2406trrr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trrr.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c2406trrl c2406trrr (by decide +kernel) c2406trrl_closed c2406trrr_closed
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 24065956477
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ccdc3c7c0df334c0c30c4cf000c3c30f3c00f1
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffffcb033c0fc3f2cfc8cf2ff37032f3c8ff2
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 24705956477
noncomputable def c2408tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc0c330f0cc033303c0c00330000c03030cc0c30330
noncomputable def c2408tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30cf0c30330cccc33030cfccc0300c00c30c30c
noncomputable def c2408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c2408tlll c2408tllr
noncomputable def c2408tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1cc0c400f1c03c70cf1
noncomputable def c2408tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cd0033700cd30334330dff3c4300dcc037330d
noncomputable def c2408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2408tlrl c2408tlrr
noncomputable def c2408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2408tll c2408tlr
noncomputable def c2408trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cb3ccd3f337fccd33337cccdcc3340ccdc33343ccd
noncomputable def c2408trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3333cbccf23000c0cf2c03c8c0f2f03cb0cf2
noncomputable def c2408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2408trll c2408trlr
noncomputable def c2408trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3c330cccc3f330f30c33030fc0c30c30c0cc3
noncomputable def c2408trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f00cff033f30cff003f3f30ffcc3000fcc03f
noncomputable def c2408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c2408trrl c2408trrr
noncomputable def c2408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c2408trl c2408trr
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2408t⟩
theorem c2408tlll_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlll.values = true := by
  decide +kernel
theorem c2408tllr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tllr.values = true := by
  decide +kernel
theorem c2408tll_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c2408tlll c2408tllr (by decide +kernel) c2408tlll_closed c2408tllr_closed
theorem c2408tlrl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlrl.values = true := by
  decide +kernel
theorem c2408tlrr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlrr.values = true := by
  decide +kernel
theorem c2408tlr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2408tlrl c2408tlrr (by decide +kernel) c2408tlrl_closed c2408tlrr_closed
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2408tll c2408tlr (by decide +kernel) c2408tll_closed c2408tlr_closed
theorem c2408trll_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trll.values = true := by
  decide +kernel
theorem c2408trlr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trlr.values = true := by
  decide +kernel
theorem c2408trl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2408trll c2408trlr (by decide +kernel) c2408trll_closed c2408trlr_closed
theorem c2408trrl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trrl.values = true := by
  decide +kernel
theorem c2408trrr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trrr.values = true := by
  decide +kernel
theorem c2408trr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c2408trrl c2408trrr (by decide +kernel) c2408trrl_closed c2408trrr_closed
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c2408trl c2408trr (by decide +kernel) c2408trl_closed c2408trr_closed
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 1972477
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cb03230340f1c3c4ccdcc30c0c0c3000c00c3c30c030c31
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 78788477
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e030f03233340320c38c3103c400c00c3c3030330f1
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 142788477
noncomputable def c2411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e030f03233340320c380f1c3c4c0c00c3c3030c400d
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2411t⟩
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  decide +kernel
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 206788477
noncomputable def c2412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c30c3b032003b30e33340f1c3c4c0c00c3c3030c4032
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2412t⟩
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  decide +kernel
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 398788477
noncomputable def c2413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c30cc3c3300c030f030000c0c030f00c00330
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c730310cc30f30cfcc3000f1
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2413tll c2413tlr
noncomputable def c2413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c33730cd300cbfcf10f3c73cf13f3c7300d
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3f0c3b00030030c030ef03c8c00ef0038c30e
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2413t⟩
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 462788477
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c7f00c3c333f0cc0c3c330f0000c330303c0c0300c
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cdf033433f13cfc7f3f1003c4f0f100cc4c331f0cc7f0f1
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f33203cc83332cccc8f332f0f34c032cc33403cd30f37c032
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030fc30ec000c00c3f0038030ecfcc8ff32ffcc8c30e
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 2) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 526788477
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f133c7cf1f030c3100c3c3030300f1
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0efc380c3fcc830e0ccb3323ccb30e
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 718788477
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e03ccccdc0c830e30c40f100c3c3030330f1
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 782788477
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cc38033c03b032003830e30340f1c3c4c0c00c3c3030c4ccd
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 846788477
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c303033c31
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b03303cf30e30c8c0e0c38f0e
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 1102788477
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf30e00cf00e33370320c383f103c70f13330030f0c0c0c30c73f1
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 1166788477
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e03cf3f2c0c83f20c380f1c3c4c0c00c3c3030c4ccd
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
