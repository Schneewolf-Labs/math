import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c340M : Machine 4 := unpackMachine4 859507287
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300013033c0c3c33f003303c000000c003c03cc0
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 862707287
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032003cb303d000f4303d000c8f00cfc030f0000000030000c0300001
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00ce3c3cbf0f23033bc033
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1025907287
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc0f20cf4032c0cc0013030f0c33000003000f003f0003d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1093107287
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013030f0c00040c00000c003c003c0
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f23f0403d00c830e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1096307287
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04f0c00040c13300fc00000c003c00c0c
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30cc80f200f433d00c830e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1099507287
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03203c830e0004cc10000c00303003d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1102707287
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f04f0c0004cc13300fc00000c003c00c0c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f303c830e0cf40320ccb033
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1109107287
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1112307287
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1115507287
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1118707287
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc13f04f0c00040c13300fc00000c003c00c0c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c830e0cf40320cc8033
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1125107287
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13030f0c0004cc00000c003c00fc0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f200f433d00c833e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1128307287
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03203c833e0004cc10000c00303003d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 1131507287
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccf3efcfbcf203c8cf20cf803d3307cc1f0300003000c0c0004032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1141107287
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c300010c040c00000c003c00c0c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc33e00f403203cb033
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
noncomputable def c355M : Machine 4 := unpackMachine4 1144307287
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0c00040c13300fc00000c003c00c0c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30cc80f200f433d00c833e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1147507287
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc33e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1150707287
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f04f0c0004cc13300fc00000c003c00c0c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf33303cf0f303c833e0cf40320ccb033
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2497907287
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf03cb03333cc00100f4c0c0000c000330032
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3777907287
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ccfc03030cc3c330300c000003000cc000f00c
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032303f7c0fd000cbc03dc0004003d300f400fd
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330cfc8f3f2fcfcbf0f2003c830f23c3c803f2
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cc00f0c3ccf0f3fc3cfc00f
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 8897907287
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c0004f000000c000c00c0c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f303cb033cccccf3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10177907287
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04c0c0000c003c00f0c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f303cb033cccccf3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 11457907287
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c000403d3300fc00000c003c00c0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3330cc80f2c0cf0f3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15297907287
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f40032000f7f0cc00004c03d0c330f00cfc03330000000030000c030f0cc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcc03ff00fc33ff3c3cfc0330c3cff0f20c3c8f0f2300cff0f3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21697907287
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c300010c043c00000c003c00c0c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f303cb033cccccf3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22977907287
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00043c13300fc00000c003c00c0c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf33300c833203cb0f3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 110707367
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c80f2303000100030003000c01
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 238707367
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00cf03efc0f83003fc3c8003e003c830f23c3c8303e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16661107387
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfc03cc030303000000c00f000f00
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc80f2033803200f4c3d3cf4c32
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16693107387
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c303c0ff00c0c3c03f000000c00f003cc0
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3203c80fe3cf40320c0403d30f4c32
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18113907387
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff003000fc303ffc3c83003003c830f23c3c8f003
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1294707427
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 7694707427
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8974707427
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 20494707427
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c80ce00fcf3d0c0403d30f4032
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21774707427
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f2033803f3cf403200f4c3d0cf4332
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 94707427
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338f3d0c0403d30f4032
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 158707427
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f20338f3d00f4c3d0cf4032
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 222707427
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc3d00c80f230f00010000c00f00003d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 414707427
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 478707427
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 542707427
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 606707427
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce000c03200f4c3d3cf40f2
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 734707427
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338f3d00f4c3d0cf4032
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 798707427
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c04c3c3cf00013c03f000000c00f003cc0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc30e033803300c80f200f4c3d3cf400e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1054707427
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338f3d0c0403d30f4032
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1118707427
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1182707427
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1246707427
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3033833303cc03200f4c3d3cf40f2
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 126707427
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330f403203c80fc0007c000000c0030f003d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 254707427
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d00c80f230f00010000c00f00003d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 446707427
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc03cc0ff003000000c00f000f00
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d000403d30f4032
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 510707427
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d0c0403d30f4032
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 574707427
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 638707427
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f80030c0c03200f4c3d3cf40f2
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 830707427
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f303c8ffd00c80fe30f400100f7c000000c0030f0cfd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1086707427
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300c80f203f8c3d000430100f4f3d
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1150707427
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33203c80fe0cf4f3d0f0403d30f4032
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1278707427
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccc3d00c80f230f00010000c00f00003d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 142707447
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03dc0004f001fc004f03cfc0f330000000030000c0f00001
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc0030c038f00efc03830f23c3cbc032000c8c032003cbf0f2
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 206707447
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc8c03df00f4003d3c007f001c00f400013c0f3f03c0c0f000000c0033000cc0f30001
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000ff00e3000f300efc3c8300e3c03b30f2f03c830f2c03c8c032f00c800f2303c8f0f2
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 398707447
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c8c0e0007c010000c0030f003d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 462707447
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c00e00c80f23038c01f004c3c0000c00000403d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 718707447
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400013c007f0010c0f0f03c000003000cc003f03c
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccf00efc038c0333c3cbf0f2000c800f20c3c8300e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1038707447
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f01f304f3c0007c013300fc00000c003c00c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c8c0e00f433d00c8f0e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1102707447
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04fc13307c01fc07cc13cf0fc030f0f000000c003300001
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf033cccf0f30c380f2303803200f433d0cc8f0e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1310707447
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 2590707447
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 3870707447
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 7710707447
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 8990707447
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 10270707447
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14110707447
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03203c8c0e0007c010000c0030f003d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 20510707447
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004f3c00040c00000c003c00c3c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e3c38032fc07cc100f40f2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 21790707447
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013cf0001f004cc00000c003c00c3c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8c0e3c38032f30403d0cf4332
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23070707447
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03203c8c0e0007c010000c0030f003d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 110707447
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f803203c8c3ef0040013004c00000300030f003d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 238707447
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4f001fc004003d0c0f3f03c000003000cc0000001
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0033c0fbf03e3c00ff0f2f00c800f23c3c8303e
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 2622707447
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03203c8c3e0007c010000c0030f003d
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 7742707447
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8032f30403d03cbc013cf00013c00000300030030f3f01
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 9022707447
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8032f30403d03c83010007c0130f00003000f003cf3f01
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 10302707447
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013cf0001f004cc00000c003c00c3c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf833200f433d00c80f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14142707447
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203c8c3e0007c010000c0030f003d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 16702707447
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203c8c3e0007c010000c0030f003d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 20542707447
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013cf0001f0043c00000c003c00c3c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf8032f307fc100f40f2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 21822707447
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04f3c0007c013300fc00000c003c00c3c
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f230f8f3e0cf40320f07fc100f4332
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 23102707447
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0007c0100f4cfc0000c0030f0ffc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3f2fff403203c8c3e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1294707467
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f403200f703d30f7c3c0007c000000c0030f3001
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc338ccef338cf2f3c80f230cbc32c3c80ce
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 7694707467
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcce003c0cef0c80f2333bc3d00f4c3d30f00003003c000004032
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 20494707467
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f430100f7f3cf0f0f3c0007cc00300cc03c000003003c00fc00c3c
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33ff3380ce333803f03cbc32fccbf3d0cf4f3d00cbcf2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1310707467
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f00001ff303f0c003300303cfcc03fc000cc03f0000000030000f00000c0
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf338030f003c8fc323ccc830ce3c0c8f33d000c80c3d000f4f03d3f0f40c32
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 2590707467
noncomputable def c431tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c56002233171580028cc3c56002233000380027100000000040171580001003c560001020f1580028cc
noncomputable def c431tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c56e9ba331715a26e8cc000ee9ba330003a26e8cc000e29ba330f158a6e8cc5c5629ba330f15a26e8cc
noncomputable def c431tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939845836) c431tlll c431tllr
noncomputable def c431tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13a67571ccdd37580000000880400ccdd37583c72014dd6171c80537580032044dd60f1ccdd3758
noncomputable def c431tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e229ba794f1a4dd3b315c69374ecc400a0113b3101e200226b4f1a0053b315c68014ecc400a4dd3b31
noncomputable def c431tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988561325) c431tlrl c431tlrr
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586380597452) c431tll c431tlr
noncomputable def c431trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ae2000162800009d33820001374ce0a2b8ba6e9e5000089ba7940003a6e9e501e2e9ba7940000044382
noncomputable def c431trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c56014d918078cdd35ba8ae3374d6e807881135ba01e200096e807880535ba8ae2014d6ea2b881135ba
noncomputable def c431trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988552098) c431trll c431trlr
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae2e9b28be2b88a6ca2f01e2e9b28bc0003a6ca1f8ae2e9db348000226ca1f01e229b28bc0003a76cd28ae229db3480002276cd25c57374d9180038113646000f374d918f15cdd364601e229db348078ba76cd2
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319668806) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385999489509) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26e9811300a6e9b91370a6e009c00200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c431t⟩
theorem c431tlll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlll.values = true := by
  decide +kernel
theorem c431tllr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tllr.values = true := by
  decide +kernel
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939845836) c431tlll c431tllr (by decide +kernel) c431tlll_closed c431tllr_closed
theorem c431tlrl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlrl.values = true := by
  decide +kernel
theorem c431tlrr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlrr.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988561325) c431tlrl c431tlrr (by decide +kernel) c431tlrl_closed c431tlrr_closed
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586380597452) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trll.values = true := by
  decide +kernel
theorem c431trlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trlr.values = true := by
  decide +kernel
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988552098) c431trll c431trlr (by decide +kernel) c431trll_closed c431trlr_closed
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319668806) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385999489509) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 3870707467
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 7710707467
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00001fc303fcc00c0f03c00ff003f00000000300003003f300
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf332003c830ce000c8f0323c0f4fc3d3ccf4fc32
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 8990707467
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40c01ff300303c0f0f3fc00fcc03f0000000030000f003f0c0
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf332003c830ce000c8f0323c0f4fc3d3ccf4fc32
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10270707467
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1000f4303cfc303fcc00f0f3fc000cc03f0000000030000f003f300
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f032030c8f33d030f4fc3d000c8fc32
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14110707467
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c560022330f1580028cc5c56000a330f1ae6d9b305c6b3b66cc000ae6d9b305c6b9b66cc000aced9b305c6a014ecc000a8113b30000e0009c4000000001005c560000400f1580004083c6a014ecc0f1aced9b30
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae229db35407880089ad01e229db354000004e99d5c576cda39000000022018ae2000a6b4003db368e43c5689da391715a2768e45c5629da390003804e8cc000e29da390f158a768e4000e89da390f15db368e4
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319362252) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5c573b65918003ced96463c573b65919715805364601e200096e8f158053646000e044d91a2b8800058a00013b64e0800066d938200000110e080005b36cd501e36cdb3562b8db36cd50000274ce0a2b880005a2
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae36cb2abe2b88a6caaf01e36cb2abc0005b2ca9f8ae39b65768000226ca9f01e229b2abe2b8ced95da8ae2044d768078ced95da8ae2014d768f15e6d96465c579b6591807880535da01e2044d768078e6d95da
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047369286) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36138197) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19b6676cdb3644ec29d80898053009c00200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319362252) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047369286) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36138197) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 16670707467
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8f032000f4f03dfc0f4f03cfc0f3f0000000030000c0f00001
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 20510707467
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x403010c0f00cc0ff3003c3cfcc03fc000cc03f0000000030000f003f0c0
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00cfc00f23f0c8f3320c33800323c0c8fc3d3c0f40c3d3ccf40c32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21790707467
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1c00925570000739b4955c0001cd611557000076204555c0001e0811557000075ce6d2102df7400025570754b000008080000000000801d54b000002000001c00024840b7dd0002155c
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d50002172d1d52d739b35f400000024971d00000e6d25c75f7550000972d00000d6115c7400006204571d1d52c85ce7db000000000840100001739b100400008204571d
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128965141569388) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x755b358811801d53588204600754e6cd60b952df0025dd3a54b7c021774e800006d25c7027dd5400002c2800008115c70200000e6c41c0800006115c7020000024971c09f75500000b22
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x78208115754b7c25ce6ddc00076cd611570001cd620455c0007620811572df740097395800070085ce56007560820811801d500008b4a00755739b2d28000021739b1f
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2015984361542) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2164482) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x82081882035881739b6cd6002170025ce6d20024a081162044d6112173825ce39b340008000080000), (unpackWindows 7 3 6 0x152df2df75f75500754754b0001c0000), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128965141569388) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2015984361542) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2164482) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23070707467
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9b8a6ccd4000e89b33500038a6ccd4be6e0022330003804e8cc3e6e29b3350f9b80028ccbe6e000a330f15800040800000000402f158000100000e0009c40f9b80088cc
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13654e08000559538201e200226b400000443820000274ce0800000022010000013a674f9bb2accd4be6e89b3350003b2accd4be6ecab335337880029ad
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072569961684) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6e014d91af9b805364601f35656ecb37cd595bb201e200096eb37c8113bb201f33656ecb37c8053bb2cde2000168807c8053bb201f2044eecb37ccd95bb2
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f2cab2b7f37cb2acadf0000cab2a7c07c8a6cadfcdf229b2b7cf9bd595666be6f565599af9bcd95666000f3655998f9bcd95666000f5655998000226ca9f
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940652102) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3537039787402) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156566ca811300a60139956226c14d800200010000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cde203c40038000), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072569961684) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940652102) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3537039787402) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 21806707467
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40001000f4f03d0c0f033fc000003000fc0003ffc
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23fff400323c0c80ffd00ff433fd3cff43ffd
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2622707467
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x430fc3c3f3f0fc0c0f0f03c000003000fc003f03c
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032303f7c0fd000cbf03d300f7c03d3c0f400fd
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f3f2fcfc8f03efc3c803f2003c830f23c3c833f2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 7742707467
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40c01fcf00303c0f0f3fc0003c03f0000000030000f003ff00
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe00f3cff32003c830fe000c8f0323c0f4fc3d3fcf4fc32
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 9022707467
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01000f43c3cfcf00303c00007fc000fc03f0000000030000f003ff00
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f803cf3fcc800f20c3f8f032030c8ff3d030f4fc3d000c8fc32
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14142707467
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f7f0fc00004f03d0c3f0f03cfc0f3f0000000030000c0f0f0fc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33fffc3f830fe3c3f8f03efc0c800f2fc0f830ff
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 16702707467
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 20542707467
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x40f010c0f00fc0fff003c3cffc03fc000fc03f0000000030000f003f3c0
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe00ffc00f23f0c8ff320c3f800323c0c8fc3d3c0f40c3d3fcf40c32
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 21822707467
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e60022ab4079d72faad00000142a740000002201000156dc80400036f0a9d3cd68ab777000380509d4000edbc2750003800281000000000400f358000408000f56de040f35beadddc
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf35a2b97ef3cd6fae5fbc00022adb9f000e0455b38003e5f56ce0000fab6e7e6bde5f5cb601e600097080005e153820000db90e080000a153829af604572d8079d5b75c2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3eb9457356df2fa81156de00142b97bead455a00200010000), (unpackWindows 4 3 5 0x1e679ac0038000), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 85107487
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3007c3c000403c00030003000c3c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300c00e00f403203c8c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 88307487
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333c3cf0c3cc30303cf0f33003c00c000003000f003f00
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc0403dc0f4301cc04c010007001f004f01
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c800e03cb0f233cb03230cbf3dccf4f3d00cbc32
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cccef3380ce303bc0ec338c03
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 91507487
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc03003803203c8c0ef0040013004c00000300030f003d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 110707487
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f803203c8c3ef0040013004c00000300030f003d
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 149107487
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc03cc030f03000000c00f000f00
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc30403dc0f70013cf3f3c0007301
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c8f32fcc8032ccf4f3dfcf4c32
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fccef3c80ce333bc03
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 152307487
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf300c3cf0f0f000000c00f003f00
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f730100070010c070c1
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323ccbf3d0cf733d3cf4032
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0ccce33cbcf2033bcce
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 155507487
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7c3d0cf733d00f703dc007301c304c3d
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fccef00ff03fc380cef03830e3c38cce
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 193907487
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003fc3c8f003003c80032f00c8f0f2000f7f03c0000730000000030000c0f3c03d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 469107487
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0c0f23cf4032033803d3cf00013c00000300030030f0c3d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 472307487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0c0f23cf4032033803d000430130f00003000f003cf0c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 475507487
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cf40320cc80ce
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 478707487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce00c80f2f00cc3d000403d30f00003000f003cf0f3d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 501107487
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00010c043c00000c003c00c3c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30c0fe3cf403203cbc03
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 504307487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00043c13300fc00000c003c00c3c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc30cc80f20cf4f3d00c80fe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 510707487
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d000430100f4c3c0000c003c00f3c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc0300c80f203fbf03
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 533107487
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0303c800e303800100f403c0000c0030f0032
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 536307487
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380010000c0030f003d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 539507487
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e000403d0000c0030f0032
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029
