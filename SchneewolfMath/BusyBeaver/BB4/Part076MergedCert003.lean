import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c3103M : Machine 4 := unpackMachine4 1342663547
noncomputable def c3103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8a056b780002817ade0000a0400381376e4aae59be6f116f966f9bc4000f7cddb916f916f9bc400245be6f12ab916f9bc45be40016f100000000100000e0009a52ab90005bc400240026f1000966f9bc4
noncomputable def c3103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7adf7cdf324155df37cc95adf7cdf3240000137cc95ade02df325eb780b7cc900017cdf32400adf375b5002a00096d400a81375b500019bb6a756f5800079500000136a7400026eda9daad60001e9415580b7cc9
noncomputable def c3103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91670709385) c3103tll c3103tlr
noncomputable def c3103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a00262b800026f938200019be4e096f5df377e55bd602ddf96ab5df377e500000114e09eb7e6f95dd05579be57756b7e6f95dd5ade5be5775eb780055dd0556002577415596f95dd7ade5be5776ab580b77e5
noncomputable def c3103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5f319577adf7cc64bc000013195705577cc64bd6b780b192f7ade02c64bd6b7df3192f5bd79be62f96f596f98beaad79be62f96f580058be002b9be62baab580058beaad65be62f815580b192f
noncomputable def c3103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2842663086) c3103trl c3103trr
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561086416349) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66f92df37cdc09b80b7001200140010000), (unpackWindows 7 3 5 0x55eb7ad6f0556b7aeab58000), c3103t⟩
theorem c3103tll_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103tll.values = true := by
  decide +kernel
theorem c3103tlr_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103tlr.values = true := by
  decide +kernel
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91670709385) c3103tll c3103tlr (by decide +kernel) c3103tll_closed c3103tlr_closed
theorem c3103trl_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103trl.values = true := by
  decide +kernel
theorem c3103trr_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103trr.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2842663086) c3103trl c3103trr (by decide +kernel) c3103trl_closed c3103trr_closed
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 2) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561086416349) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 2622663547
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03f40f233fbc310000c3c00c4c3d
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 7742663547
noncomputable def c3105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff80fd30f4f3d03cbcf1f0c7f313cf00000c00c3c00c7ff1
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  decide +kernel
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 9022663547
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff80fd30f4f3d03cbcf10cc7f3100c400030f0f3cf0c7ff1
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 14142663547
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf3f00310000c3c33f3c31
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc0f20ff4ffdfff4cfe
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 15422663547
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd03cbcfe03f4c3df0f40310000c3cf0c4cfd
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 16702663547
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03f40f233fbc310000c3c00c4c3d
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 20542663547
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c310cc4f3c00003c030f0031
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff80fdffc4c3d3cf40f2
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 21822663547
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3d3ff00310000c3c33f3c31
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcfff03c83f20ff4ffdfff4cfe
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 23102663547
noncomputable def c3112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x98e6a740004e39a9d05560001226fbb800079500000136a757778000281ddde0000a040038131ccc000000004000038002694000f19c73300000002281
noncomputable def c3112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x377dce33bc5aaee02c773777d9633bc5055738cef1577dce33bc505560026f141559633bc5002a00096d577d8005bc5ddf60016f1577d9633bc5
noncomputable def c3112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936549672869) c3112tll c3112tlr
noncomputable def c3112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaee00162fafbb80058be002a00262b800a96338ae002b38ce2b80000045382000098cce0800a81315e5aaef19c7736fbbc671dcd002b19c57940004e33382
noncomputable def c3112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x177dc6719dfddf719c677d77d80b19dfddf602c677c155c6719df000004c675c00046719d7beee58ce3baabbce338eebeef38ce3b815580b19df
noncomputable def c3112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936572950766) c3112trl c3112trr
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3280147783117) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e332c6719c409880b1001200140010000), (unpackWindows 7 3 5 0x1bbed77ddf77aaee00541558000), c3112t⟩
theorem c3112tll_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tll.values = true := by
  decide +kernel
theorem c3112tlr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tlr.values = true := by
  decide +kernel
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936549672869) c3112tll c3112tlr (by decide +kernel) c3112tll_closed c3112tlr_closed
theorem c3112trl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112trl.values = true := by
  decide +kernel
theorem c3112trr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112trr.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936572950766) c3112trl c3112trr (by decide +kernel) c3112trl_closed c3112trr_closed
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3280147783117) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 78671547
noncomputable def c3113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038cf203cb0f2f3c8cfd03f70fd00c400030f3c3cc0c7cfd
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3113t⟩
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  decide +kernel
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 398671547
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b003f0c80fd30c80f230f403100f7c000000c0030f3c3d
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 1038671547
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d00c433d3cf4c3c0000cc0f303c3c
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf233f7cfd03cbcf2
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 430671547
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 1301079547
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0338c0f03f4c313cc40f23cf30c030f03000003000cc00031
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 1304279547
noncomputable def c3118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0338c0f03f43313cc40f200c4c3c3cf33000003000c300c31
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3118t⟩
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  decide +kernel
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 1333079547
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf33c030f30c00003000cc003c0
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303c0fd30c43313cc40f2
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 5185879547
noncomputable def c3120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303ccf203cb0f2f3c8cfd03f70fd00c400030f3c3cc0c7cfd
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  decide +kernel
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 14465879547
noncomputable def c3121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2f00c0310003c0030f0c3d
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3121t⟩
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  decide +kernel
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 15105879547
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfffff40f2f3f43fd3ff7c33
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 15365079547
noncomputable def c3123tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1cb9df840129df9d9256a77e76495a00b9d90d71f9df5c8dc7e77d7004803e76435c3e77d70d70b9df5c8dc2e77d7001c008b140000000802370000b1435c0003c92370f9df5c
noncomputable def c3123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x8e57e75da658c02d9718e52e75da4001f9e1493652e75da4d95f9d7690009df3474d4400090900008b34763540005010077e77e123440005010000021404000f9e149
noncomputable def c3123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 486137732) c3123tll c3123tlr
noncomputable def c3123trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x258c015c569630057118034025c460003d948d80002147020009e11c08001f652363659df8e74d9403e39d8e500f8e74d9402e39d00d9df65c658e77d9718e500b8e7639677e39d
noncomputable def c3123trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xd7e795fe58df9e57f00d3e795fc034b9e57f9632e795fe58cf9e57f00d00244be58e75dc9696300044be395f65a8e8e52d96a38d95f65a8e00d9d7725a58c00153f
noncomputable def c3123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 58329553550) c3123trl c3123trr
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 872667505) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x7e73e72e79df00f00b002000), (unpackWindows 5 2 6 0x8e536596300d000), c3123t⟩
theorem c3123tll_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tll.values = true := by
  decide +kernel
theorem c3123tlr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tlr.values = true := by
  decide +kernel
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 486137732) c3123tll c3123tlr (by decide +kernel) c3123tll_closed c3123tlr_closed
theorem c3123trl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123trl.values = true := by
  decide +kernel
theorem c3123trr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123trr.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 58329553550) c3123trl c3123trr (by decide +kernel) c3123trl_closed c3123trr_closed
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 872667505) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 15419479547
noncomputable def c3124tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11dd667577c8005bed04d60001224000004d99d00009dd66757778000281cdde0000a04003813bac4000000004000038002694000fb8eeb100000002281
noncomputable def c3124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4771382002600276bb37cc771bed00000114e080002771382cdf25dc6fb4135c771bed04d60026fb41359771bed5df25dc6fb577cc771bed
noncomputable def c3124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113551341) c3124tll c3124tlr
noncomputable def c3124trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdf3b8ee37a6bb9771de6cdf202ee378135ee3b8de5df3b8ee3780006e3b8ce04d602ee37af9b8005dbe00271dc76ba6bb8005dbe000004ee33977c80bb8de
noncomputable def c3124trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9813b5d70027b8ed75ef9b80bbcc79aefb8ef31ef9bee3bcc79aee0001e9c00980025b79aef1dc779af9bc771de6be6e0001e5e6bb80bbcc7
noncomputable def c3124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271581703654) c3124trl c3124trr
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2574720430) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e3b027602ee3b89771001200140010000), (unpackWindows 7 3 5 0x19be577cdf379aee004c1358000), c3124t⟩
theorem c3124tll_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124tll.values = true := by
  decide +kernel
theorem c3124tlr_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124tlr.values = true := by
  decide +kernel
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113551341) c3124tll c3124tlr (by decide +kernel) c3124tll_closed c3124tlr_closed
theorem c3124trl_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124trl.values = true := by
  decide +kernel
theorem c3124trr_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124trr.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271581703654) c3124trl c3124trr (by decide +kernel) c3124trl_closed c3124trr_closed
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 2) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2574720430) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 15422679547
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fccfef3fbc3ff3f40fd33f40310000c3cf0c40f2
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 17025879547
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3ff0c8cfdf3f40f2f0f403130f4c3c0003c00f0f00fd
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 18305879547
noncomputable def c3127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400030f00fd
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3127t⟩
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  decide +kernel
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 18945879547
noncomputable def c3128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cfffd03c8c3f0ff403103f4cfc0000c3cf3f0ffd
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3128t⟩
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  decide +kernel
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 25089879547
noncomputable def c3129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff40f203f400030f003133f4c3f
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  decide +kernel
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 15617919547
noncomputable def c3130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0cc3d0000c3c00c40fd
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3130t⟩
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  decide +kernel
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 837119547
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fccff0ffc03f30fc000303c30f0cfc
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce0f38fce0ff40f20fc4ff103f43f2
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 843519547
noncomputable def c3132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f400fd000f7003d300f7303c000c730000000030000c0f30031
noncomputable def c3132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ef003b00f2303cbc0f2300cbc032303f7c0fdc00c800f2
noncomputable def c3132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c3132tll c3132tlr
noncomputable def c3132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03cff0ce003cf00f30c33b30cecc038f00efc038f0ce
noncomputable def c3132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f30cfcf33f300fcf03f3cc3ccf0f3fc3ccc3f3
noncomputable def c3132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3132trl c3132trr
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3132t⟩
theorem c3132tll_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tll.values = true := by
  decide +kernel
theorem c3132tlr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tlr.values = true := by
  decide +kernel
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c3132tll c3132tlr (by decide +kernel) c3132tll_closed c3132tlr_closed
theorem c3132trl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trl.values = true := by
  decide +kernel
theorem c3132trr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trr.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3132trl c3132trr (by decide +kernel) c3132trl_closed c3132trr_closed
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 16257919547
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcfc3d0000c3c00c40fd
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 1032199567
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3033830d03c80330cc4f3c00c43c000000c030f000d
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 843519567
noncomputable def c3135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb032c0f403203c8031c0c4c3c0000c00f0f003d
noncomputable def c3135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f3380f3c3cc0cec338c0e003b00ef038cce
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3135t⟩
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tl.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tr.values = true := by
  decide +kernel
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 3854695567
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c3c3cf00c00000c003c00cc0
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0ce003c33200f433d00c80f2
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 16654639567
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f203380310003c0030f0c0d
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 16654703567
noncomputable def c3138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc4f3fc000c70031cc0f033fc00000f0000c0f333fc
noncomputable def c3138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c8c0fd0c0cb3032cc0f400fd0cfc733f10c0f700fd
noncomputable def c3138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c3138tll c3138tlr
noncomputable def c3138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cecc33800cec0338c0ce33fc83ff2303c80ff2c3fcb3ff2
noncomputable def c3138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ffcc03f00fff03ffcff38003fc3f38cfce0ff3b003f
noncomputable def c3138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c3138trl c3138trr
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3138t⟩
theorem c3138tll_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tll.values = true := by
  decide +kernel
theorem c3138tlr_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tlr.values = true := by
  decide +kernel
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c3138tll c3138tlr (by decide +kernel) c3138tll_closed c3138tlr_closed
theorem c3138trl_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138trl.values = true := by
  decide +kernel
theorem c3138trr_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138trr.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c3138trl c3138trr (by decide +kernel) c3138trl_closed c3138trr_closed
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 2) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 155399567
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c33203c80ce00c400d0000cc030f030d
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 795399567
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc34300dcc034030d0c0f000310000030c03c3033031
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f330338c033003cc00f200cc83332cccc800ce
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 155479567
noncomputable def c3141tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47326ca8e0003b5b2a380472d6ca8e0003c9b2a38000ed93a8e000381b2a38000000004010bc8000694000e0009a5011c81b2a38
noncomputable def c3141tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11cb64d6dc8c72d6b5b7011cc9ad6dc8c7326b5b7231c81ad6dc04720035b7231c800d6dc047206b5b7011cb5ad6dc
noncomputable def c3141tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939842120) c3141tlll c3141tllr
noncomputable def c3141tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11400025b5000026d227400049d489d0000d9522750b40000281047206c9b7011cb5b26dc047326c9b700000002281
noncomputable def c3141tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11449adbc98c5006b6f2411435adbc98c50d6b6f26314000dbc90450d6caee411449b2bb904500036f2411401adbc9
noncomputable def c3141tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74089966521) c3141tlrl c3141tlrr
noncomputable def c3141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412889036508) c3141tll c3141tlr
noncomputable def c3141trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22858005ca20000d938e0800009b23820000013647800000453820450d936f26314364dbc90022d95239400049ce382
noncomputable def c3141trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x364e746046326df288008b657ca2045006c9cb8118b5b7ca2002206df28811881b7ca20022d6df288008c9b7ca2
noncomputable def c3141trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2338647202) c3141trll c3141trlr
noncomputable def c3141trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118c9ad9660022d6b6598118b5ad966002326b659800881ad9660022d6c9d1800049b27468a16003659811881ad966
noncomputable def c3141trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118c9b24530022d6c914c118b5b2453002326c914c00881b24538a16000102c008804d4530022d93914c11881b2453
noncomputable def c3141trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2338642278) c3141trrl c3141trrr
noncomputable def c3141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56305478) c3141trl c3141trr
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2410627652553) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9364d6c80d9364e6c9b26b5ad681ad009a00340010000), (unpackWindows 5 3 5 0x2310023142c1140000), c3141t⟩
theorem c3141tlll_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tlll.values = true := by
  decide +kernel
theorem c3141tllr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tllr.values = true := by
  decide +kernel
theorem c3141tll_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939842120) c3141tlll c3141tllr (by decide +kernel) c3141tlll_closed c3141tllr_closed
theorem c3141tlrl_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tlrl.values = true := by
  decide +kernel
theorem c3141tlrr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tlrr.values = true := by
  decide +kernel
theorem c3141tlr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74089966521) c3141tlrl c3141tlrr (by decide +kernel) c3141tlrl_closed c3141tlrr_closed
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412889036508) c3141tll c3141tlr (by decide +kernel) c3141tll_closed c3141tlr_closed
theorem c3141trll_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trll.values = true := by
  decide +kernel
theorem c3141trlr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trlr.values = true := by
  decide +kernel
theorem c3141trl_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2338647202) c3141trll c3141trlr (by decide +kernel) c3141trll_closed c3141trlr_closed
theorem c3141trrl_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trrl.values = true := by
  decide +kernel
theorem c3141trrr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trrr.values = true := by
  decide +kernel
theorem c3141trr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2338642278) c3141trrl c3141trrr (by decide +kernel) c3141trrl_closed c3141trrr_closed
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56305478) c3141trl c3141trr (by decide +kernel) c3141trl_closed c3141trr_closed
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2410627652553) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 795479567
noncomputable def c3142tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a04003804da484ad20000a04003baf8a38000000004000038002694000f87628e0003def8a38
noncomputable def c3142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114e08114baf7be104537bdef84114970ebe10000ec522740005f1489d045200096d4114e1d7be1
noncomputable def c3142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10176669) c3142tll c3142tlr
noncomputable def c3142trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x237bdf098008e1d7c260022ebdf09a2958005c2600017c38e0800009b238200000136478008970ec26
noncomputable def c3142trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x237be134c008e1d84d30022ebe134e295800048b00018761d180003af874600017be1d18008804d4d3
noncomputable def c3142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74223159086) c3142trl c3142trr
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61924226) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdf0ebe30ec00b8bdeeebdf0eb970e009a00140010000), (unpackWindows 4 3 5 0x2314ac1148000), c3142t⟩
theorem c3142tll_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tll.values = true := by
  decide +kernel
theorem c3142tlr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tlr.values = true := by
  decide +kernel
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10176669) c3142tll c3142tlr (by decide +kernel) c3142tll_closed c3142tlr_closed
theorem c3142trl_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142trl.values = true := by
  decide +kernel
theorem c3142trr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142trr.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74223159086) c3142trl c3142trr (by decide +kernel) c3142trl_closed c3142trr_closed
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61924226) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 222567567
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33830300c400030f00f2
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 2846567567
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0f20000c3c00c40ce
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 15646567567
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030cc310000c3c00c40f2
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 2142567567
noncomputable def c3146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f03380f233c8cce00c4f3cfcf0c3c00000c0f0f0331
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3146t⟩
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  decide +kernel
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 3422567567
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc00c40f133f3cfc0000c3cf0f0ffc
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f38fce0ccc0ce33c83f23fc8cce
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 4702567567
noncomputable def c3148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0ce333833300c40f20000c3cf0f0cf2
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  decide +kernel
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 8542567567
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f33c80ce333bf3c00c7c3c0000c3c3cf00f2
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 9822567567
noncomputable def c3150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30f33c80ce333bf3c00c7c3c0000c3c3cf00f2
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3150t⟩
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  decide +kernel
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 16222567567
noncomputable def c3151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc403133c7cfc0000c3cf0f3ffc
noncomputable def c3151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce0ccccce33c8ff203383ce
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3151t⟩
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  decide +kernel
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 17502567567
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0ce333833300c40f20000c3cf0f0cf2
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 21342567567
noncomputable def c3153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc33f03380f233c8cce00c4f3cfcf0c3c00000c0f0f0331
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3153t⟩
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  decide +kernel
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 22622567567
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cfc3ff3ffc3cf3f3c0000c3cf0f0cfc
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3ce3f383333fc80ce03c8cf20fc8cce
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 23902567567
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33c80ce333bf3c00c7c3c0000c3c3cf00f2
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 25182567567
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fccce3c380ce0ccccf200c40f23cf000030f3c3cfcf0c0e
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 8606567567
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c33333cc0f20000c3c00c40ce
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 21406567567
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f033803103c8cfc0000c3c3ff03ce
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 1064199567
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3cf00310cc4fc00000cc00f00c3c
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcf0333c340f203fb333
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 16680239567
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c80f203f80310003c0030f0c0d
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 1323439567
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c3c0003000f000031
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe03c8c3ef0f8cfe
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 2603439567
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c0df037c32f0f00310003c0030f3031
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fef3c8c3ef0f8cfe
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 7723439567
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c4c0df034c3c0003c0000f3c3c
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe30fbc3e03fbcfe
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 15403439567
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c0df0340310003c0030f0c31
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 16683439567
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03f80f230f803f30c8c0df034c3c0003c0000c7c32
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 20523439567
noncomputable def c3166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf00c00003c00fc03cc0
noncomputable def c3166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c3433133f3cfc00c4c0d
noncomputable def c3166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3166tll c3166tlr
noncomputable def c3166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cf83f2fcc80f2f3c8c3e
noncomputable def c3166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcffe33fbcfe0ffbffe
noncomputable def c3166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3166trl c3166trr
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3166t⟩
theorem c3166tll_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tll.values = true := by
  decide +kernel
theorem c3166tlr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tlr.values = true := by
  decide +kernel
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3166tll c3166tlr (by decide +kernel) c3166tll_closed c3166tlr_closed
theorem c3166trl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166trl.values = true := by
  decide +kernel
theorem c3166trr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166trr.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3166trl c3166trr (by decide +kernel) c3166trl_closed c3166trr_closed
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 23083439567
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfef0f80fef3f80f2f037c3200c4000f000c3c3034c3e
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 1323519567
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c803130f7c3dc0f0c3c0003c0000f3c3c
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcfe033cccff0f80fe33cbcf230f8cfe
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 3883519567
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbc32f0f4c3203c8031c0c4c3c0003c00f0f0c3d
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f80cfc33c0fec3f8c3e00fb03ef0f8cfe
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 7723519567
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d00c4f3cfcf0c3df0f3cc030f03000003c00fc0033c
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff3f80fe33f80cf3cf8c3ef0f80f2f0cbf32f3cbf3e
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 10283519567
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f2003c8f032fc0c830f23c0f7f03c000c4303c00003f0003c0f3f03d
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff0fe0c3f8f0fe0c33cf33efccf8033e3c0fbf03e0ccf800fe
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 2) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 14123519567
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3df0f7c3c0003c0030f0031
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 15403519567
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0fe03c8c3e03fcc3df0f4c3c0003c0000c7c32
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 16683519567
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03f8c3ef0f80fff0c8c3df0f4c3c0003c0000c40f2
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 20523519567
noncomputable def c3175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c3175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d0cc4c3df0f7ffcf3f03fc3ff0031
noncomputable def c3175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3175tll c3175tlr
noncomputable def c3175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2f0cbf3203c83f2
noncomputable def c3175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fe03f8cfef3f8ffe
noncomputable def c3175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3175trl c3175trr
noncomputable def c3175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3175tl c3175tr
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3175t⟩
theorem c3175tll_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tll.values = true := by
  decide +kernel
theorem c3175tlr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tlr.values = true := by
  decide +kernel
theorem c3175tl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3175tll c3175tlr (by decide +kernel) c3175tll_closed c3175tlr_closed
theorem c3175trl_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175trl.values = true := by
  decide +kernel
theorem c3175trr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175trr.values = true := by
  decide +kernel
theorem c3175tr_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3175trl c3175trr (by decide +kernel) c3175trl_closed c3175trr_closed
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3175tl c3175tr (by decide +kernel) c3175tl_closed c3175tr_closed
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 23083519567
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3df0c80f233f00310003c0030f0c3d
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 3886695567
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dcccf3303c0ccf00031cf3000cc00f30030c0000033000cc300303c
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c0cfe333fb300f003f80cf2333c800f230cf4c032303c8c0fe
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 14126719567
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe30fc0310003c0030f0c3d
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 16686639567
noncomputable def c3179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fef0c80f200fcc0df034c3c0003c0000c4c32
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3179t⟩
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  decide +kernel
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 24558567567
noncomputable def c3180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000c3c00c40fe
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3180t⟩
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  decide +kernel
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 25198567567
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f333f8ffe03c800030f003103f8c3f
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 14398567567
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f00f2
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 16958567567
noncomputable def c3183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f20000c3c00c4c3e
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3183t⟩
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  decide +kernel
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 830583567
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337c00d0c334f0cd000c7003100000303ccc0f0c00d
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfccc0fe303cbc0f2003fbc0fe
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 2) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 830591567
noncomputable def c3185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x340031c00c4303c000003000cc003303c
noncomputable def c3185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cbf0cd000c830cdf0034f00dfc03730cd
noncomputable def c3185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c3185tll c3185tlr
noncomputable def c3185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f800fec03f8c03e003cb00f2f03cbc03e
noncomputable def c3185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcfc3f33cfcc03f3cc3ccf0f3fc3cf03f3
noncomputable def c3185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3185trl c3185trr
noncomputable def c3185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3185tl c3185tr
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3185t⟩
theorem c3185tll_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tll.values = true := by
  decide +kernel
theorem c3185tlr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tlr.values = true := by
  decide +kernel
theorem c3185tl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c3185tll c3185tlr (by decide +kernel) c3185tll_closed c3185tlr_closed
theorem c3185trl_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185trl.values = true := by
  decide +kernel
theorem c3185trr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185trr.values = true := by
  decide +kernel
theorem c3185tr_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3185trl c3185trr (by decide +kernel) c3185trl_closed c3185trr_closed
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 2) c3185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3185tl c3185tr (by decide +kernel) c3185tl_closed c3185tr_closed
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 12414567567
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc3f333f8ff203f8ffe03cbffc00c7c3c0000c3cf3f0cf2
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 15038567567
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff0cfc0000c3cf0f3cfc
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe03f8cfe0ff83f3
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 17598567567
noncomputable def c3188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fe0fcc0f20000c3c00c7c3e
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3188t⟩
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  decide +kernel
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 2196967587
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3c0cf330000030000c030c0
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0ce30c4f3103c80f3
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 2200167587
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf30c00003000cc0003c
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0ce0cc4f3103c80f3
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 2228967587
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003c30f033cc3003c00003000cc033c0
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c0f230c43313cc40fe
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 2581063587
noncomputable def c3192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03383ce0cf4ff100f40f23cc403130c4c3c00003003cf0cf1
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3192t⟩
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  decide +kernel
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 2613063587
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0fe0ff833d3fc403d03c8f3130c43313cf00000f00c3c00c4cf1
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 2945879587
noncomputable def c3194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030ccc3300c33d03c8f0300c433c3cf003c000030030f003d
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c3194t⟩
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  decide +kernel
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 3585879587
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc43fc00c4f3c00003c030f00fc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f33fccf330cf40f230cccf3
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 4878567587
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f300cc00e0c383330cc4f3c00c43c000000c030f00f2
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 3883519587
noncomputable def c3197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30c80f200f80310003c0030f0c3d
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3197t⟩
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  decide +kernel
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 4270567587
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030ccc3300c03e0cf8f0300c433c3cf003c000030030f00f2
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 4910567587
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc43fc00c4f3c00003c030f00fc
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f33fccf3300f833e30cccf3
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 5313903587
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0f20fc800f00f403103c4c3c0000c0033f0032
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 5908967587
noncomputable def c3201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c43331030c43c310fcc43c3c000c40f000000003000c0f03031
noncomputable def c3201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f0033c0f33030cc03330003c03ce03f3800ce0ffc400f2033380033
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c3201t⟩
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tl.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tr.values = true := by
  decide +kernel
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 5944167587
noncomputable def c3202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc3f203f800f0fc403130c4cfc0000c3c3ff00f2
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3202t⟩
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  decide +kernel
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 5947367587
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf03f8033003cc3103c8cfc0000c3c00c43f2
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 5953823587
noncomputable def c3204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc3203c803300c400d0003c0030f0c0d
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3204t⟩
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  decide +kernel
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 5953903587
noncomputable def c3205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f230c80f200ccc3d00c43f133f0000f000c3c3ff00fd
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3205t⟩
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  decide +kernel
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 5953919587
noncomputable def c3206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f00c4c3d0003c0030f0c32
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3206t⟩
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  decide +kernel
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 11073839587
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310037cc030f0f3c3c03f000000c00f000cc0
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f200cc00f30c83320c34f0d00c8f32
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 10245071587
noncomputable def c3208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30e033c0f20cf433233c80313cf3f3c30f00000300cc0f0f0331
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3208t⟩
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  decide +kernel
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 10261071587
noncomputable def c3209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf33c833203c830e00c4f3cfcf0c3c0000cc0f0f033d
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3209t⟩
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  decide +kernel
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 10293071587
noncomputable def c3210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c33e033c0f20cf433233c80313cf3f3c30f00000300cc0f0f0331
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3210t⟩
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  decide +kernel
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 10305879587
noncomputable def c3211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33203c8cc330f00310000cc0c0f033d
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3211t⟩
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  decide +kernel
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 11713767587
noncomputable def c3212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c0cf00c400030f00f2
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3212t⟩
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  decide +kernel
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 12033871587
noncomputable def c3213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3cc030f0f000000c00f003f00
noncomputable def c3213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8f3dfcf4c3dfcf003100f7c3d
noncomputable def c3213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3213tll c3213tlr
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f000c30303cbc323ccbf32f3c8c0f
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3213t⟩
theorem c3213tll_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tll.values = true := by
  decide +kernel
theorem c3213tlr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tlr.values = true := by
  decide +kernel
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3213tll c3213tlr (by decide +kernel) c3213tll_closed c3213tlr_closed
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 12353823587
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3330c3c0cf03c8cf23c34c323cc8033
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 12353903587
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff0031f3f3f3c33f0ffcf0f3fc030f3f000003c00f300f3c
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf0c3c0330ccc0cf0fc80f233c8c323cf40fd3cc8ff2
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 12353919587
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ccc30f033ccf230c8f3203c8033
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 15380975587
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03c80ce3034c313cc4f0d3cf30c030f03000003000cc00031
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 15384175587
noncomputable def c3218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff03c80ce30343313cc4f0d00c4c3c3cf33000003000c300c31
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3218t⟩
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  decide +kernel
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 15387375587
noncomputable def c3219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x313300c3c3cf00c00003000cc030c0
noncomputable def c3219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cc80f2033830d0cc4f313034f0d
noncomputable def c3219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3219tl c3219tr
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219tl_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tl.values = true := by
  decide +kernel
theorem c3219tr_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219tr.values = true := by
  decide +kernel
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3219tl c3219tr (by decide +kernel) c3219tl_closed c3219tr_closed
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 15412975587
noncomputable def c3220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf33c030f30c00003000cc003c0
noncomputable def c3220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f203f8c0d30c43313cc4f0d
noncomputable def c3220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3220tl c3220tr
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220tl_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tl.values = true := by
  decide +kernel
theorem c3220tr_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220tr.values = true := by
  decide +kernel
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3220tl c3220tr (by decide +kernel) c3220tl_closed c3220tr_closed
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 15425799587
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff00333cbcf203fc0f23037c0d00c400030f3c3cc0c70f2
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 15745799587
noncomputable def c3222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2000f00300c400d0000c0030f0c0d
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3222t⟩
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  decide +kernel
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 16385799587
noncomputable def c3223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3cf00310cc4fc00000cc00f00c3c
noncomputable def c3223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc3cc3f3cfcf3333c340f2c0cc0f3
noncomputable def c3223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3223tl c3223tr
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223tl_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tl.values = true := by
  decide +kernel
theorem c3223tr_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223tr.values = true := by
  decide +kernel
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3223tl c3223tr (by decide +kernel) c3223tl_closed c3223tr_closed
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 15403439587
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c0df0340310003c0030f0c31
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00fcc3ff0fccfe30fbc3e03fbcfe
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 15422663587
noncomputable def c3225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f80f233f80ff33f4c3df0f40310000c3cf0c7cfd
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3225t⟩
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  decide +kernel
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 15745879587
noncomputable def c3226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03cbc0300c400030f0c3d
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  decide +kernel
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 15617895587
noncomputable def c3227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0c0310000c3c03f0c3d
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3227t⟩
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  decide +kernel
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 16257895587
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3ff003130f4cfc0000c3c03f03fc
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc0f2f3f4ffdfff43f3
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 17028967587
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3c0cf330000030000c030c0
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce030cc0e30c4f3103c8f0e
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 17092967587
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf30c00003000cc0003c
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce030cc0e0cc4f3103c8f0e
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 17220967587
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf30c00003000cc0003c
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c303030cf0e3cc40f230380ce
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 17668967587
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003c30f033cc3003c00003000cc033c0
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c380ce03cc0f230c43313cc4c0e
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 16651415587
noncomputable def c3233t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e003fcc00d300c800f20c0f00031000003000cc000000d
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c3233t⟩
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 2) c3233t.values = true := by
  decide +kernel
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 16651495587
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dcccf3303c0ccf00031cf3000cc00f30030c0000033000cc300303c
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff003fc330eccc38c0ff0c0380cf2333c800f230cf4c032303cb300e
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 2) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 16718567587
noncomputable def c3235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0ff33ff003303bc0e03fccf203cb0f200c400030f3c3cc0c7cf2
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3235t⟩
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  decide +kernel
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 17742567587
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383cec0cccf10000c3c00c40f2
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 16670623587
noncomputable def c3237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcc3203c8c0e00c400d0003c0030f0c0d
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3237t⟩
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  decide +kernel
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 16670639587
noncomputable def c3238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2303803f00c4c0d0003c0030f0c32
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3238t⟩
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  decide +kernel
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 16670663587
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbc32f0f4c3203c8031f0c4c3c0003c00f0f0c3d
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3cfff3f03fcc3ff0ffccef038cce00fc33f
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 16670703587
noncomputable def c3240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff0031f0f0cfc0003c0030f3cfc
noncomputable def c3240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c32f0c80f20ff4ffd03f4cfdf3f7ffd
noncomputable def c3240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3240tll c3240tlr
noncomputable def c3240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcce3f3bfce303bc0e0fc8ff2ffc8cce
noncomputable def c3240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3240trl c3240trr
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3240t⟩
theorem c3240tll_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tll.values = true := by
  decide +kernel
theorem c3240tlr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tlr.values = true := by
  decide +kernel
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3240tll c3240tlr (by decide +kernel) c3240tll_closed c3240tlr_closed
theorem c3240trl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trl.values = true := by
  decide +kernel
theorem c3240trr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trr.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3240trl c3240trr (by decide +kernel) c3240trl_closed c3240trr_closed
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 16670719587
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2303803f00c4c3d0003c0030f0c32
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 16677039587
noncomputable def c3242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f230f803f00c4c0d0003c0030f0c32
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3242t⟩
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  decide +kernel
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 16677119587
noncomputable def c3243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f230f80310003c0030f0c3d
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  decide +kernel
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 16680215587
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8c3e33fbc310000c3c00c7c0d
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 16680239587
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c0df0340310003c0030f3c31
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0ffcfe03c8c3e33f803f
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 16680295587
noncomputable def c3246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0f230f8cfe00c7c310000c3c33f3c3d
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3246t⟩
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  decide +kernel
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 16683415587
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c0c800f20c0f8003100003f0000c0f0f00d
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 2) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 16683439587
noncomputable def c3248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0ff00fc0f230f8c3f30c8c0df034c3c0003c0000c7c32
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3248t⟩
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  decide +kernel
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 16683495587
noncomputable def c3249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032fc0c800313c0f7f03d0c3f0f0fc00003f0000c0f3f0fc
noncomputable def c3249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc00ff00ffc33ff0c3f8f0fe0c0f8f03efc0fbf0fe
noncomputable def c3249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c3249tl c3249tr
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3249t⟩
theorem c3249tl_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tl.values = true := by
  decide +kernel
theorem c3249tr_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249tr.values = true := by
  decide +kernel
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 2) c3249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c3249tl c3249tr (by decide +kernel) c3249tl_closed c3249tr_closed
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 16683519587
noncomputable def c3250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e03c8c3e03fcc3df0f4c3c0003c0000c7c32
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3250t⟩
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  decide +kernel
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 17070567587
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 16948967587
noncomputable def c3252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0c0310000c3c03f00f2
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3252t⟩
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  decide +kernel
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 17588967587
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3ff003103c8cfc0000c3c03f03fc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fffffe33fbcfe3ff83f3
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 18004967587
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c31f0c7f3cccf0f3c00c4c3c00f303ccc00000c000300c30033c
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcf3f30ffc3ffcfccc3fc0c0c3f3380f20338ccef00fcc3
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 18036967587
noncomputable def c3255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf303c30f333cc3003c00003000cc033c0
noncomputable def c3255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43313ff3ffcc3f03fccff0031
noncomputable def c3255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3255tll c3255tlr
noncomputable def c3255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc3f30c3c3f3fbc0303c80fe33fbf03
noncomputable def c3255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c3255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3255trl c3255trr
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3255t⟩
theorem c3255tll_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tll.values = true := by
  decide +kernel
theorem c3255tlr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tlr.values = true := by
  decide +kernel
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3255tll c3255tlr (by decide +kernel) c3255tll_closed c3255tlr_closed
theorem c3255trl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trl.values = true := by
  decide +kernel
theorem c3255trr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trr.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3255trl c3255trr (by decide +kernel) c3255trl_closed c3255trr_closed
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 18113775587
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c800dc037032f0f00310000c0030f3031
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 18113911587
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803dc0f7032f0f00310000c0030f3031
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcc3f33cbcf2f00fc3f
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 18305767587
noncomputable def c3258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f00c400030f00f2
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3258t⟩
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  decide +kernel
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 18369815587
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cf0d0cc4c0d3cf000000f0c3c00c40f2
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 18369823587
noncomputable def c3260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03cbc0330fc00d0000c3c00c4c0d
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3260t⟩
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  decide +kernel
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 18369839587
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff300fc0300fcc0d03c80310000c3c0034003
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 18369895587
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433130f40fc0000c3c3cf0031
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 18369903587
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f40310fc4cfc0000c3c3ff0c3d
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f2fff40f2f00c0ff
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 18369919587
noncomputable def c3264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d0000c3c00c40f2
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3264t⟩
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  decide +kernel
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 18494567587
noncomputable def c3265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f20000c3c00c4c3e
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3265t⟩
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  decide +kernel
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 18625815587
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc0f3f0ffc0d00c4c0d30f0000f00003cf0f00f2
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 18625823587
noncomputable def c3267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffc0d03cbc3300c400d0003c0030f0c0d
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3267t⟩
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  decide +kernel
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 18625895587
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803130f7c3d03f0cfc0003c0030f3cfc
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 18625903587
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f4ffc00c4c3c0003c0033f03f1
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f2fff40f2f0cc0ff
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 18740967587
noncomputable def c3270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff033003c8f0fefc3fbf3fc000c433fc00000303c3cff3f031
noncomputable def c3270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3270t⟩
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tl.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tr.values = true := by
  decide +kernel
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 18747367587
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ff80f20fc8cfe3ff00310000c3c33f3c31
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 18750567587
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3333fbcfef0c400030f003103c8c3f
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c3273M : Machine 4 := unpackMachine4 18753815587
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032000c4f00dfc034f03c00003f0000c0f3f03c
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff003fc30ff3c3fcf03f3c0cff0330c0fff03f
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 18753823587
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff0c80f2f0cc00d3034c3c0003c0000c7c0d
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 18753895587
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8f0333c0f7f03dfc0c8f0fcfc3f0303c00003f0000c3f00031
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff0ff00ffc33ff003fc30ff0c0fcf03ffc0fcf0ff
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 2) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 18753903587
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f4ffc00c4c3c0003c0033f03f1
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fc0f2fff7c320fcbc3f
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 18753919587
noncomputable def c3277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0c8c3df0f4c3c0003c0000c40f2
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3277t⟩
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  decide +kernel
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 18945767587
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cc03103c8cfc0000c3cf3f0c3f
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 19009775587
noncomputable def c3279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff343cd3f34ccd00c43f1f3373fc33f03fc03f0000c0f0c3cc3f0ffc
noncomputable def c3279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcffffcc3f33fcccf30fcbc33f3ccc3f
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3279t⟩
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  decide +kernel
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 19009815587
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2ff340f2f3343f13334fcd3ff3f3c33f033c0000c3c3cf0031
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 19009823587
noncomputable def c3281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3ff3cfc33fccfff33f3430d3334f3c0000c3c00c40f2
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3281t⟩
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  decide +kernel
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 19009839587
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3f2f0cffcd0f34fcd03c8ccd00c40f133f000030f0f3c3ff3ccd
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 19009895587
noncomputable def c3283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd03c80310fc4cfd0ff0ffc0000c3c33f3ffc
noncomputable def c3283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  decide +kernel
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 19009903587
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd3ff00310000c3c33f03f1
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcbc3330fccff
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 19009919587
noncomputable def c3285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cfcfd03c80310000c3c33f4c3f
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3285t⟩
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  decide +kernel
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 19092967587
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfce33380f20fcbcce3ff3f3c33f033c0000c3c3cf0031
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 19124967587
noncomputable def c3287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803103c83f20ff0ffc0000c3c33f3ffc
noncomputable def c3287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3287t⟩
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tl.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287tr.values = true := by
  decide +kernel
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 24542567587
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c0f20000c3c00c40ce
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 24548967587
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f00f2
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 24558567587
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0f20000c3c00c40fe
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 24833871587
noncomputable def c3291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df3f3ffc00c4c3c0000cc03f03c3c
noncomputable def c3291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c303c8cf23fc80ff
noncomputable def c3291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3291tl c3291tr
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291tl_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tl.values = true := by
  decide +kernel
theorem c3291tr_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291tr.values = true := by
  decide +kernel
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3291tl c3291tr (by decide +kernel) c3291tl_closed c3291tr_closed
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 25089879587
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fccffd03c80310000c3c33f7c3f
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 25188967587
noncomputable def c3293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcffe0fcccff03cbffc00c7c3c0000c3cf3f0cfe
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3293t⟩
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  decide +kernel
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 25198567587
noncomputable def c3294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcccfe3ff80310000c3c03cbc3f
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3294t⟩
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  decide +kernel
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
