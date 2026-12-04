import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def c344M : Machine 4 := unpackMachine4 17374835217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd3c0cbf03d3c3f7f0fdfc00400c1000c3f0300ccc030c1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0ccfc0c330c0fcf03ffc038030e00cc8f0f23c03bf033
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 2142723217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c3803330383323cc830ef3040c13307c0100c0330fc04c32
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 3422723217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f010304cc1f00430100c00013004f01
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c38f0e00cc00e30c83323cc8c0e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4702723217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320304cc1f304f0100c0c01f007f01
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0e00ccc0e0cc8f32003830e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 5982731217
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0c0f0cc3830f200c380c3300cc8f0c13c03400c1000c3c0300c3043332
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 8542723217
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f0c38f323038f0e30c8cc1f307f0100c3c010304332
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 9822723217
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c13307c0100c00013004f01
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c38f0e00cc00e30c83323cc8c0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 11102723217
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320304cc1f304f0100c0c01f007f01
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0e00ccc0e0cc8f32003830e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 12382723217
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f0c38f323038f0e30c8cc1f307f0100c3c010304332
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 14942771217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1fc040c13304f3000c0c300cc3c01
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00ccc0e30c83323cc830e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 14942851217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc10fc3c0100c0c303cc3f01
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e3c380330cc8f32ff040fd30c8c0e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 14942875217
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc103f7cc10304cc13f04ff0f004f3000c0c3033c3f01
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3f380330fcc30e3c38f3230c83323038cce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 16222723217
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f0100c0c01f007f01
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00ccc0e0cc8f32003830e
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 17502723217
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0c38f323038f0e30c8cc1f307f0100c3c010304332
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 18782731217
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf00d00cc833320c304f0c1000c3c03000307f0c1
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff333030fc3c3f030cc33330cc38f30efcc38f333
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 21342723217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07f0100c00f0f0040c1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00ccc0e30c83323cc830e
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 22622723217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0c38f323038f0e30c8cc1f307f0100c3c010304332
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 23902731217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc13f07f010304cc1c3c33f000c3030ccc3c01
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0e0c38f0e0cc8f323034f0d30c80f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 25182723217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cc0f30c38f323038f0e30c8cc1f307f0100c3c010304332
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 2206723217
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1535ad6f0bc54000dbc2f15006d6f0bc5436b5bc009d0dbcae000000000602f150000180027401f2b8009d35bcae0
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e080048f95e690012de579a53788dade29000e000dc453788003e294de201b78a5378b5ade29
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26e000e2ec00057984834de2000143c09bb5bcc460001caf309809b807cc46026e36f31180000dd2483
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26ede563cc004f2bcbe3026e3e563cc0048f98d5f4de201f155d3788dbc5574de2d6f155c004b798d5f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208413131) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 452894) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe578d6f06de007c6f2a3e5403735ad1b5a01b40018000), (unpackWindows 4 3 5 0x26e9bc40048000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208413131) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 452894) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 3486723217
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc04c0100c0001c007c01
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cbcc103070c13304032
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc3bc0efcc800e303830e
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4766723217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cff00f030ccf033fc0cc3333f003bc03200cc800c1000c330010c304030e
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 8606723237
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc830e0304cc1f30400c303033000c3030ccc3c0c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33fc3803330cff33
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 8606723257
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8cc100cbf01cc04f010307c01c004c01f0300300030c0c0004301
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f303fc0ff3ccf33fccc00f30cc30e00ccc0e0cc800ef03bc33
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8606723277
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03c33333c3cff03300c38f033030cc03320c307c032cc00400303c033f00c00307c00e
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 8606723337
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccc30e3304332f0300300030c0c0304033
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 8606723377
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0e33040320cc8c013c04c0c00c000cf0300c1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf330c3803330cff33
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8606723397
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333043320c3bc0c00c000c30300c1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3cc0ff03fcf3f0ccf33fccc00f
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8606723457
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc800efc040c13304c01f004c3c00c003cf0f0f01
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc033f03830e30cff33
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8606723477
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0cbcc130c83320307c01fc04c3c00c003cf0f0cc1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003ff33f3ccc0ff0cc03330ccf0ef03830efc38f33
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 8606723537
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cc13ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cc30e3f0433200cff33
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 8606723577
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff03c030f3c3cc0c330cccff00f00c3830c100cc8f03c000c00c300030430ce
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 8606723597
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00cccc1fcf00c10ccbc3c0cf003c00c033030f0f3c
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033fcf3303ff33f0ccf3303cfc0f
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 15006739217
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c130043013c07f30f3c3c3000c0c303cc0001
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff370cd3337ccd0c3730df30400dc0340cd
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc3b00e0c3b30e3ccbf32c0c8332ccc800e
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc03fc0fcc3f3ccff33c0ccc33f0cfcf3
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 15006747217
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0cc8ccdf334fcdf3c00c100c3c30fcc0cc1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf33fccfcf300ccc330c3b30ec33bc33
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15006755217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc80332c0cc8f0cdc0337c0cdfc33730c1c030430c1fc0c000300c0c330300030400cd
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0ff003ff00fff0f3fccccf0f3000fc33333f0cffc33c30cf030ef0c380c33f30cf3333
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15006779217
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9ae2d6b3d8c62000f0b409adad6b3d4d5e000f0b40005ad6b2500018b5ac95f188003c2d000f6b598440005ad6201000e000d846315800018000000000602af580001800000000c804003e2d6611
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23188078b45abe201e2d15f188078b457c623c5ad153578f16b45abe23c5ad163188f16b457c638b5ad15357e2d6b45abe38b5ad15f18dad6b454d5f6b5ad16af8dad6b458c636b5ad16318e2d6b45
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473772349) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1357dad68db001201b2b2c004daccacb026b6b59ece318800058f026a000decc09ae2d67b30001664920c0005acc91e0000364920c0005ac438200123c5ad540000064382000001b2479357800058f
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231880038e38c6201e236df1880038e3abe201e236df188f168db8c623c5a36df1880788db4d5e3c5a36df18e2d68db8c638b5a36d357e2d68db7c636b5a36e318dad68dbabe38b5a36eaf88f168db
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953019484379) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303210837) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c5b16b5ad6b59801b00018000), (unpackWindows 7 3 5 0x4d6318be31abe29abc0048000), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473772349) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953019484379) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303210837) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 15006787217
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3335c6318f8ccd6000e3e333580718f8ccd638c63e009e8e3ebe8000000006032f58000180027a01fafa009ec63ebe8
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e080048fd7f7500131f5fdd53998e31f2d000e000d8453978003f2d4e6601c7cb5399c631f2d
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x272000decc0005fda4834e5e000163c09cc63ed4e0001ebfb49809c807ed3e027238fb5380000d94483
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2731f5e7ec004fafeceb02723f5e7ec0048fdaee74e6601f977d3998e3e5df4e6718f977c004c7daee7
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208405203) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 444958) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf5fd18f871f007e8fae3f5e3188e3100e201b00018000), (unpackWindows 5 3 5 0x1394e669cbc0048000), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208405203) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 444958) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 15006819217
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c3c01fc04f3000c0c30f0c3f30
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3df304c3df0f7f3d
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0efc3bc0efff4332303830e
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcc3ff0ffcf3f0ccf33fccc03f
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 15006827217
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbc0ef3f4ffdfff40c13307f3000c3c30f3c0cfd
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3ccc3ff0ffc333ccc033fc3bcce30cff33
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 15006835217
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff03f00c380c330ccccf0fdfc3f400c1000c3f0300c3040332
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 16286723217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef304332003bf010307c0100c0c013c04cc1
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fff3ff3cc03f30ffc333ccc0333c3bf0e30cff33
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 17566723217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc303f3c0fc333300c380c333c3ccf00efc0c803320c3040030fc00400c13c0cbf00e
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 21406723237
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x96c348b7150025b4522dc546dc8114514521b720003451486dc8034514520025b0002dc5425b71145280b096dc0034a02c25b70345280b000004967dc240000000000c01b7200000030025b70000080b1b7200000d148
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xf4526523125b700003320496cf4514523125b3c00d148c496cf0d1452310003c349948c400000000c4010001c00034844001c0d25a07c01c803452656007204514995800071149681f096cf0000d231
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7834023795032) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x25b0d130f720096d144c3dc800004994963e0096c345258f8025b4514963e0096c00cc3dc80000003107020000000d25878001c0d264c8125b703451320496dc45144c810007114993204025b0034963e
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x90d259f6f0002514967dbc96d50d148b670002526526d6c96d500348b6725b5514522d9c025b0d26554b0096d1499552c96d500000b0f000003496240c0000652589030096c0003552c000900349b5b
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1234374514) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165871640398977) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x114990d26514960d25926524514834520034914510d14400d10000c0000), (unpackWindows 5 3 6 0x96dc00070025b000240000), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7834023795032) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1234374514) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165871640398977) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21406723337
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f0c3333cccf03030c00c000c3030f0c
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff33f3cfc3f30cfc330cc830e00ccf33
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 21406723377
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc38f0e3f04cc10f04332ff33ccc3f300cc00c00f033300c1
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f00fcc3ffcfff33f3cfc3300ccc333ccfff3
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 21406723397
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333f04cc10f04332ff33ccc3f300cc00c00f033300c1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3ccf33f0cc333fccfff3
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 21406723477
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3bc0e0c383320f04fc130380c13ff3ffc33f003003c00fcf3f0cc1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f00fcc3f3cffcf33ccff3330cfcceff38033f0cfff3
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 21406723537
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f043320304cc10f043fc3ff0cfc00c03f0f3f3ffc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f3ccff3300ccc33f0cfcf3
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21406723577
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c380f3200c383fc100f0433c100cc830c13fff000c13f3f00030033c0f0fc3cff03cc1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffffcfffcfffff3ffccfc0f3ffc3fcfff33f3ccf3f30fccc3fce030cc33333c3cff03f
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 21406723597
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380333f04cc10f04332fff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 23966731217
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff04cc1f304fc1c3c33f000c3030ccc00c1
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefc380ce333830e3c3433203c8f0e
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333cfc33ff3803330cc333
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3ffc3fffcc03f30fc33f
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1182731217
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380330cc8c0d3c340f233073f0030733000c3030c3c0fc1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 8862739217
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370c13307cc1cc07f0100c3001f0040c1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c38f0e00cc0f230c83323cc8c0e
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 21662739217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c304cc1f307301fc0700100c00f0f0040c1
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f303830e3c383323cc8f0dff04c0d30c80f2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1182747217
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc10c30730c10f3073301000c33001cf00400c1
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332300c8cc3200cc8330dcc0343c0dcf037330d
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce00c38c30e00338c00e303c80cf2333c8cc0e
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cf0cc03330cccc0c33333383033cc0cc3c33
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 2462755217
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf975389673e0003f290000000c8040038003711000e375389400b3b3ecd09f143765be0f3b006ecd0000000006027c500001803ced96bb3427c535d96f8
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e7d977900000190e08079fb2ee6d9ce6000dde6739bb2d77901e6d767d6400067d9f593ce6000f914f39e7d9e4501e63767d64079806ee6d
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696764645161) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e5db9f23ce601fa7c807980719f201e7ecc67c80038ddb9f23ce601ba938f39e5aea4e0001ecf8e08000006ea1e0001ecba878003bb3ea4e
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7e7b2edd39cf8ecf959c0798dd4b4f01e6d752d3c07e006edd300019f52c7cf3e00038bb0000375120c00065d44839cf8000143cf3e67d98bb
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046333876722) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61379458) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x767d9f65aec8dd9cba83753d9765ae00dcecb40018000), (unpackWindows 5 3 5 0x4e7c3ce603cc0038000), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696764645161) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046333876722) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61379458) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8862755217
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0cc80cd3c37f0d3334cc13037c3000c0c300307c0d
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3c00fcccf0f3c03c30e00ccff233cbcf2ffcb033
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15262755217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc630000f0b4f188003b3d8c6c000f0b636c0003c2db630000f0b40000003201000e000d846d858000180000000006023658000180c61600006000038d92b25
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c6c000decc07b006cacb8db0000163ed8c000058fc630000163c0038d958da0000364920c000006c91e00000190e08000324938201e201be36a31b000058f
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346917717) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1b2401b00018000), (unpackWindows 8 3 5 0xc6316c6236c46363c6203c40038000), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346917717) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 21662755217
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1ffc00c133043f000c0cf0f3c0ff0
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff343cd3f37f0d3037c0d3c37ccd
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc30e00ccff203c8cf2f3cbff2
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fc3cf3f3c0fc0ff
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1182811297
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3753294f368003cc56cda00032940000003201000e000dc45b968000ca501f201baf432d9800050c9b7200014332dc8000180000000006026dc80001809b660001430079806e55c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x375120cf3500038bb6cd4000120e6dc80096aa01e601c5aa9b9500004839b660025aa80003a89382000001ba8780038dd79e56cda000e795b9680039e500000190e0b2d980096aa
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045421898213) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ba801b80018000), (unpackWindows 9 3 5 0x4db9cb6736cc079b72d6cda79b40038000), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045421898213) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1182811337
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c000c00c3c30fcc0c0c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc80f20c38cfd3304c3d3cf4ffd
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1182811537
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc380333ff433203c8c3d3cf43c10304cc13f04cfd
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 8862819217
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c38033303833203c830e30f4cc1f307f0100c3c010304f3d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 21662819217
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07f0100c00f0f0040c1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c38f0e00cc0f230f4f3d0cc8c0e
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 2462835217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8fc130f4f3d0304cc100c00f00fc03c1
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffccfcf3ffcc0330c38cce3f3bc33
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 8862835217
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f3d0cc8fc100c00c13304c3d
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333338fce00cff33
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 21662835217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f04c3d3cf4cc100c00f003043c1
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccfcf3ffcc0330c38cce3f3bc33
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1182851437
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3f3c03f3cfcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00cc3323ff7ffd03c8f3d33f4fc10304cc130f7cfd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1317131297
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f343320cf80c100c0cf00330cc1
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 7717131297
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f343320cf80c100c0cf00330cc1
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 20517131297
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3040cc0f303f000c00f033c0ff0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3320f04fc10f3433e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 21797131297
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f343320cf80c100c0cf00330cc1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 23077131297
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf803f0f3433203c80c13304cf000c30300330c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 1189131397
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20cf8f0d3304fc130343cd
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 1317131497
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cd0cc833e03f00c100c303033c0cc1
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 8997131497
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cd0cc833e0304cc100c0cf003f000d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 20517131497
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f343320cf80c100c0cf003f0cc1
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 101147297
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34cc1f3043cd30300c100c0cf0f3c30c1
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033cf80fec3f833e0ccb3323ccb33e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 165147297
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3343cdf3070c133040cd3004c0c0004cf000c0c30f3c00c1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb0033cf833eccf80fe00fb3323ccb0323f340320ccb03e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 229147297
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f37cc1c304cc10334c0c3004cf000c0c30f3c00c1
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec00cf3e0cfb33e03f8f3200f83323f34032cccb03e
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 293147297
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34cc1f3043cd30300c100c0cf0f3c30c1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fec3f80030cfb33e0ccb3323cc8f3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 421147297
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec00c03e0f343320cf80c13304cf000c0c3030300cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 485147297
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb00300f83cd0cc833e3304c010304cf000c0c3030300cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 549147297
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccdf3070c133040cdf007cf03033c3000c0c3033c00c1
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb0033cf833eccf80fec0f8f3200f83323f34c32ccc8c3e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 741147297
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3343cd3307cc10334c0c0304cf000c0c30f3c30c1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0cf33e3cf80fe3cc803e3f34332ccc833e
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 805147297
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f37cc1c304cc10334c0c3004cf000c0c30f3c00c1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fb033ccf8f3e03f803ec0fb3323f343323cc833e
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 869147297
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccdf3070c133040cdf007cf03033c3000c0c3033c00c1
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb0333cf833eccf80fec0f8f3200f83323f34c32ccc8c3e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 933147297
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3043cdcf340c1c307cf000c0cf03030cc1
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303fb0fec0cf33e3cfbf32ccc8f320cfbf3e
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 1061147297
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3320cf80fe0304cc100c0cf030303cd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1125147297
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3320cf80fe0304cc100c0cf030303cd
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1189147297
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf340cdf307c0dc3370c130040c1f3c003030c0cf03030cc1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f8f3e0cfb33efcf803e33cbcf23ccb0320ccb332fccb03e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 101147497
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3307cc10f34c3c0304cf000c3030f3c30c1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef00cf3efcf80fefcc833e0ccb3323ccb33e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 165147497
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc130f3001f004cf000c0c30f0c3cf0
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd3307cc10334ccd
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ccbf3200f8332ff34c32f0cb332
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3f8f3ef0f833eccfbf3e
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 229147497
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd0334cc1f3070cd0304c3c3004cf000c0c30f3c30c1
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fbc03fcfb33e3cf80fec0fbf3200fb332c0c83323cc833e
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 293147497
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcdf3043cdcf340c1c307cf000c0cf030f0cc1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0303fb0fe000f33e3cfbf32ccc8f320cfbf3e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 421147497
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3320cf80fe0304cc100c0cf030f03cd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 485147497
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3343cd3034cc1f3040cd0304c3c3004cf000c0c30f3c30c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fef00cf3e0cfb33e03f8f3200f83323f37032cccb03e
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 549147497
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd0334cc1f3070cd0307cf030f3c3000c0c3033c30c1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fef00cf3e0cfb33e03f803ec0fb3323f343323cc8c3e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 741147497
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccd0334cc1f3070cd0307cf030f3c3000c0c3033c30c1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0fe3cf833eccfbf3e00f8f32fcc83323f37fcdcccb03e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 805147497
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3cf004cf000c0c30f0c3cf0
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd3307cc10334ccd
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c444tll c444tlr
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0fec3f8f3e0cfb33efcf8c3e00fb03e3ccbfcd0ccb332fccbc3e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 869147497
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3cf004cf000c0c30f0c3cf0
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd3307cc10334ccd
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbf3200fb332ff37c320cc8f32
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0fec3f8f3ef0f833eccfbf3e
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 933147497
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3320cf80fe0304cc100c0cf030f03cd
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1125147497
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340cd3307cc1c334c3c0304cf000c0c30f3c30c1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fbc33ccf8f3e03f803ec0fb3323f343323cc833e
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1189147497
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc0fe0cc833e33f80c13304c3c00c0cf0f0f03cd
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 1317155257
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33e003c3320f3403200f8cc130040c1003003030c0cf000040cd
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1317155277
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0cf800f0cc83cd00c803e3304c010304cf000c0c3000300cd
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1317155457
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00f83cd0cc833e3304c010304cf000c0c3000f00cd
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1317155477
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cdc304cc1f30403cf004cf000c3c30f3c00c1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccf8f3ec03cf3230f83323f34c32ccc833e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 2661155217
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3320cf8003330400d00c0cf003043cd
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 2789155217
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1330400100c0c3033c0c01
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c03e0f340320cc833e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 3301155217
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340c1330400100c0c3033c0c01
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003c03e0f340320cc833e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 3429155217
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10004c01f004cf000c0c30f0c3cf0
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd3307cc100370cd
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8f3200f833200cb03230cb332
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c0330cfb33e3cf800f
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 3877155217
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00f80320cc833e03340c13304cf000c0c3030043cd
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 5221155217
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33e000c00f33043cd00c0cf00304332
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 5349155217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf000c00f00f80320cc833e03340c13304cf000c0c3030043cd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 5861155217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0cc833e00cccc10334cf000c0c3003043cd
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 5989155217
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f34ccd3307cc10f37c010304cf000c3c30f3c30c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cc00fc03c33eccf8f320ccb33230f8f3e
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 11749155217
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c307cf000c0c3033c0c01
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8fcd00c83cd30340cdc3373cd
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c462tll c462tlr
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033f303c00c3033c0cf3e0cfb33e00f8f3203cb0f2c0f8003
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 12389155217
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0370c13307cc1f3c3c0100c3c3033c00c1
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8fcdf3343cdcf37fcd
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cf8c3efcc8cf2f3cbc3e
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffccf00f033f33330cfc330cccf33
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 14117155257
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd33040c1c307cc1c007cf03033c3000c0c3033c3c01
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00ff33e3cfb03f30fb3323cc8c32cf34fcd0cc833e
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14117155277
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f37cc1c304cc10334c0c3004cf000c0c30f3c00c1
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcf3e0cfb33e00fcf3200f83323f37032cccb03e
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 14117155457
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3070c133040cdf007cf030f3c3000c0c3033c00c1
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03fccf8f3ec0fcf3230f8332cf34fcdccc833e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 14117155477
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c3cf004cf000c0c30f0c3cf0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f370cd3307cc10334ccd
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c467tll c467tlr
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fff3eccf8f3e00ffc3efcc8c3ecccbfcdf0c83323cc833e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 15461155217
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf37cc130343cd03070c100c0cf0f3c0cc1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3cfb00303fc33e0ccb3323ccb33e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 15589155217
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cd0337cc130370cdc304c010304cf000c0c30f3c0cc1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff003ccf8f3e00fc03ec0fb33200c83323cc833e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 16101155217
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f34c0d3307cc10334c010304cf000c0c30f3c30c1
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff033ccf8f3e00fc03ec0fb3323f343323cc833e
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 16229155217
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd3334c0d3307cc103340c13007c0133c003030c3c30f3c30c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff033ccf8f3e00fcc3e00fb03eccc8fcd30c83323cc833e
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part136
