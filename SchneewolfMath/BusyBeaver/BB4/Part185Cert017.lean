import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2063M : Machine 4 := unpackMachine4 2621055477
noncomputable def c2063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f3303c003f33030000c3c0300c0c0303c
noncomputable def c2063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400fdc03f4003d003c700f13c3c4c03d
noncomputable def c2063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2063tll c2063tlr
noncomputable def c2063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3c0fcfc3f3c30cf0033f00cfcc33c33fe0c0f8f03ec0f0b03fd3c00803c230f0b33fe
noncomputable def c2063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2063tl c2063tr
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2063t⟩
theorem c2063tll_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tll.values = true := by
  decide +kernel
theorem c2063tlr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tlr.values = true := by
  decide +kernel
theorem c2063tl_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2063tll c2063tlr (by decide +kernel) c2063tll_closed c2063tlr_closed
theorem c2063tr_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063tr.values = true := by
  decide +kernel
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2063tl c2063tr (by decide +kernel) c2063tl_closed c2063tr_closed
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 2621095477
noncomputable def c2064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe033cc3e0ff43c233f803d03c43f103f003003c03f00ff00fd
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2064t⟩
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  decide +kernel
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 2621103477
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f003d
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 4284967477
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc3e0cf8f3e03c43c200c033003f003e
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 4924967477
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83f10f083fc00c03f003f00f1
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033cffe03f8cfe0ff80f3
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 4988967477
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033cffe33f83fe03ccc3e0f0803e03c403003f03fc0fc40fe
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 5564967477
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3c200c00fc03c4c3e
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 5628967477
noncomputable def c2070tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6136173da4e3001a40002138c8109000084e3064d85cf6938c1938000d774f184e00035dd3c0000000000c0244e0000003000001800034c5000065cf6935c
noncomputable def c2070tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x64c00002c3909130000d7810000000c5180800003da5c6026138173da8d040190000223790000173da5c66041e000223311938173da8d0469130000d781
noncomputable def c2070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c2070tll c2070tlr
noncomputable def c2070trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4d84cf6a3620936130d73e06a4e040022391e801933da8d8828109000d73d39381d0000d55e4244c0000808800060088e4420069000d73d3801930d73e06a
noncomputable def c2070trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x138100d73da931938000d541dd84e0003550770001835cf6a4c00060002d04f190780000200e041e00000c0f00640000078bd38100000de57
noncomputable def c2070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289772853528579) c2070trl c2070trr
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 115530325303330) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x5cf6800d70d73c00080000c0000), (unpackWindows 15 3 6 0x204240069184e019382041e6136064d84244c69134d84c01934e0400190000180000), c2070t⟩
theorem c2070tll_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tll.values = true := by
  decide +kernel
theorem c2070tlr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tlr.values = true := by
  decide +kernel
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c2070tll c2070tlr (by decide +kernel) c2070tll_closed c2070tlr_closed
theorem c2070trl_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trl.values = true := by
  decide +kernel
theorem c2070trr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070trr.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289772853528579) c2070trl c2070trr (by decide +kernel) c2070trl_closed c2070trr_closed
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 2) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 115530325303330) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 6204967477
noncomputable def c2071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cccfe3ff800f0f080f10fc40fc00c00f00ff0c3e
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2071t⟩
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  decide +kernel
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 6268967477
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c033003c3c200c00fc03c4c3e
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 7740967477
noncomputable def c2073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf80f100c033003f03c2
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2073t⟩
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  decide +kernel
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 9084967477
noncomputable def c2074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2074tll c2074tlr
noncomputable def c2074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3e3cf80fe0f0b3c2030b0c23308fc2
noncomputable def c2074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c30ffb3fe3ff8fc3
noncomputable def c2074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2074trl c2074trr
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2074t⟩
theorem c2074tll_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tll.values = true := by
  decide +kernel
theorem c2074tlr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tlr.values = true := by
  decide +kernel
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2074tll c2074tlr (by decide +kernel) c2074tll_closed c2074tlr_closed
theorem c2074trl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trl.values = true := by
  decide +kernel
theorem c2074trr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074trr.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2074trl c2074trr (by decide +kernel) c2074trl_closed c2074trr_closed
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 9212967477
noncomputable def c2075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2075tll c2075tlr
noncomputable def c2075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3e3cf80fe0f0b3c2030b0c23308fc2
noncomputable def c2075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c30ffb3fe3ff8fc3
noncomputable def c2075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2075trl c2075trr
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2075t⟩
theorem c2075tll_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tll.values = true := by
  decide +kernel
theorem c2075tlr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tlr.values = true := by
  decide +kernel
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2075tll c2075tlr (by decide +kernel) c2075tll_closed c2075tlr_closed
theorem c2075trl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trl.values = true := by
  decide +kernel
theorem c2075trr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075trr.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2075trl c2075trr (by decide +kernel) c2075trl_closed c2075trr_closed
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 9276967477
noncomputable def c2076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2076tll c2076tlr
noncomputable def c2076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3e3cf80fe0f0b3c2030b0c23308fc2
noncomputable def c2076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0f0f3c30ffb3fe3ff8fc3
noncomputable def c2076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2076trl c2076trr
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2076t⟩
theorem c2076tll_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tll.values = true := by
  decide +kernel
theorem c2076tlr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tlr.values = true := by
  decide +kernel
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2076tll c2076tlr (by decide +kernel) c2076tll_closed c2076tlr_closed
theorem c2076trl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trl.values = true := by
  decide +kernel
theorem c2076trr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076trr.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2076trl c2076trr (by decide +kernel) c2076trl_closed c2076trr_closed
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 9404967477
noncomputable def c2077tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33130ff0cffc033f000fc303f0ccfc03cf0033c30cf00f30000c0c030300f0cf3c
noncomputable def c2077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf30803c20330830c2cc3083cc2033c430f1cc3c73f31cccc43f31003c73002
noncomputable def c2077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2077tll c2077tlr
noncomputable def c2077trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f803fe033fb3f3ecc3f8ccfecccfb303e0ccfb3fc2ccf083fc20c0f83f3e
noncomputable def c2077trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf0ff0f33c303f0c03c3ccffb3ffe0cf0f3fc3
noncomputable def c2077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2077trl c2077trr
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2077t⟩
theorem c2077tll_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tll.values = true := by
  decide +kernel
theorem c2077tlr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tlr.values = true := by
  decide +kernel
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2077tll c2077tlr (by decide +kernel) c2077tll_closed c2077tlr_closed
theorem c2077trl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trl.values = true := by
  decide +kernel
theorem c2077trr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077trr.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2077trl c2077trr (by decide +kernel) c2077trl_closed c2077trr_closed
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 9532967477
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf30f00fc333000c303003c33f0
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x302cc08ff10fc73f130080f1c3c7331cff03313cc4cf1
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2078tll c2078tlr
noncomputable def c2078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe33f8f3e0cfb33e03fb3c23f08cc2030b0c20f08c3e
noncomputable def c2078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c3cff8ffec30f3c3
noncomputable def c2078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2078trl c2078trr
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078trl_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trl.values = true := by
  decide +kernel
theorem c2078trr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078trr.values = true := by
  decide +kernel
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2078trl c2078trr (by decide +kernel) c2078trl_closed c2078trr_closed
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 9596967477
noncomputable def c2079tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0031c3f333c03f03fcc0f33f000f333000c3030c3c033c
noncomputable def c2079tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c23308f023fc4c0203080f1c3c733130c43313cc4cf1
noncomputable def c2079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2079tll c2079tlr
noncomputable def c2079trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300cffe0ffb3fe000c0fec3f8c3ecf08fc23cf8cfe
noncomputable def c2079trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33cfc3003c3c3cc0cf03cf0f00f
noncomputable def c2079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2079trl c2079trr
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2079t⟩
theorem c2079tll_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tll.values = true := by
  decide +kernel
theorem c2079tlr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tlr.values = true := by
  decide +kernel
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2079tll c2079tlr (by decide +kernel) c2079tll_closed c2079tlr_closed
theorem c2079trl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079trl.values = true := by
  decide +kernel
theorem c2079trr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079trr.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2079trl c2079trr (by decide +kernel) c2079trl_closed c2079trr_closed
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 10044967477
noncomputable def c2080tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cf0c33c03cf0c03c000c0c03003fc0033c
noncomputable def c2080tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc40ffc33ff003fc303f00cfc333f0c3fc
noncomputable def c2080tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c2080tlll c2080tllr
noncomputable def c2080tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc430f1cc3c73f31cccc40f310fcc400f1
noncomputable def c2080tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0803c20cf083cc20c30b30c20330b3cc2
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2080tlrl c2080tlrr
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2080tll c2080tlr
noncomputable def c2080trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcfb333e0fcfb303e0ff0b3fc20c0f8333e
noncomputable def c2080trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff803fe30ff83cfecc3f80cfe333fb3cfe
noncomputable def c2080trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c2080trll c2080trlr
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3ccccf3033c0ccf00f3f3ff303fcc3ff30cfcc3ffecfff803f3ccfcc00cf
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2080t⟩
theorem c2080tlll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlll.values = true := by
  decide +kernel
theorem c2080tllr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tllr.values = true := by
  decide +kernel
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c2080tlll c2080tllr (by decide +kernel) c2080tlll_closed c2080tllr_closed
theorem c2080tlrl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlrl.values = true := by
  decide +kernel
theorem c2080tlrr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlrr.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2080tlrl c2080tlrr (by decide +kernel) c2080tlrl_closed c2080tlrr_closed
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trll.values = true := by
  decide +kernel
theorem c2080trlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trlr.values = true := by
  decide +kernel
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c2080trll c2080trlr (by decide +kernel) c2080trll_closed c2080trlr_closed
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 10172967477
noncomputable def c2081tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2081tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2081tll c2081tlr
noncomputable def c2081trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3e3cf80fe0f0b3c2030b0c23308fc2
noncomputable def c2081trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf3f30ffb3fe3ff8ff3
noncomputable def c2081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2081trl c2081trr
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2081t⟩
theorem c2081tll_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tll.values = true := by
  decide +kernel
theorem c2081tlr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tlr.values = true := by
  decide +kernel
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2081tll c2081tlr (by decide +kernel) c2081tll_closed c2081tlr_closed
theorem c2081trl_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081trl.values = true := by
  decide +kernel
theorem c2081trr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081trr.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2081trl c2081trr (by decide +kernel) c2081trl_closed c2081trr_closed
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 10236967477
noncomputable def c2082tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2082tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2082tll c2082tlr
noncomputable def c2082trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3e3cf80fe0f0b3c2030b0c23308fc2
noncomputable def c2082trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf3f30ffb3fe3ff8ff3
noncomputable def c2082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2082trl c2082trr
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2082t⟩
theorem c2082tll_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tll.values = true := by
  decide +kernel
theorem c2082tlr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tlr.values = true := by
  decide +kernel
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2082tll c2082tlr (by decide +kernel) c2082tll_closed c2082tlr_closed
theorem c2082trl_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trl.values = true := by
  decide +kernel
theorem c2082trr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082trr.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2082trl c2082trr (by decide +kernel) c2082trl_closed c2082trr_closed
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 10300967477
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33f83c230f8ffe0fc43fc03c43f000c00f003f0302
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 11708967477
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403003f03c2
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 11964967477
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e0c0c3c200c00fc03c4c3e
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 12604967477
noncomputable def c2086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3ff8f3e33f83330f080f10fc40fc00c00f00ff0c3e
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2086t⟩
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  decide +kernel
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 12668967477
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e0ccc3c200c00fc03c4c3e
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 14140967477
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf08f002fc008f0f1fcff000f1fc3c433fc3c3f3f0fcfc0f00030f00c0303c003f0f3fc
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffcff800ff0cffbf03e3c3fbf0fe3cffbf0ff
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 15420991477
noncomputable def c2089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfc20f0b3c230fb0f130370fc00c00fc03c7002
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2089t⟩
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  decide +kernel
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 15421055477
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f3f03c003f3f030000c3c0303c0c0f03c
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4303d003c4f0f1fc3c7f03d
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2090tll c2090tlr
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff0ff003fcf0ff03ffcf3fefc0f833fe00f08f3fdfcff7f0020c0fbf3fe
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 15421063477
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe30f8cfe03ffcfdf0f4cfd03c403003f3c3130f43c2
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 15421071477
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf08f002fc008f3fdfc3f433fdfcff7f03dfc3c4303d003c40030f00c000fc3c3c4f0fd
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffcff800ff0cffbf03e3c3fbf0fe3cffbf0ff
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 15421095477
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 15421103477
noncomputable def c2094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2094t⟩
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  decide +kernel
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 15421119477
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 16700967477
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 18364967477
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fe0c0f833fefc00bf0f13c00803c2003c7f03c003f0303c000c3c0303c0f0f0f1
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc00ff3c3fc303f3c00ff003fc0fc33ff
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 18748967477
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80f100c00fcf0c43c2
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 19004967477
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0ff30f80f10f08cfc00c00fcf3f3c3e
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 20540967477
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe3ff80f10fc40fc00c03f00ff03c2
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 21820967477
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe03c43f100c00fc0ff03c2
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 23100967477
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 24764967477
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe3cf8cfe0f0c0f10f080fc00c03300ff0c3e
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 25404967477
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fcc0f10fc40fc00c03f00ff03c2
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 25468967477
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe0fcc3f10f083fc00c00fc03c4c3e
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 1283367497
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c20f380f100c303003f0cf1
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 1286599497
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c20f3800f03c4cf100c303003f00cd
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 1286615497
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c430f133fc000fc033f0c0f0333c00330000c0c03003cc0c3f0
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f00f380fce0c03c03cd03f3400cd0cfc43ff10333403c2
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 1286663497
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f40f1c3c4cf1c3f0c3100c303003f3c31
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccce0f3b3ce3f080ce03f43c2cf0b0ce
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1286679497
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c20f380f100c303003f0cf1
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 1286695497
noncomputable def c2111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x335037d62f11140df58bc3350000e2f0cd43eafaa84450fabeaa111400038bc445001beaa0003006faa8335001beaa1114000018000000000600cd40000180000c000da500033eafaa8
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22888df5ba1019b57d6e840668df5ba16a22000ee862888003ba16a2237d6e840000df5999000157d666400355f56cc445157d62f00030df56cc0000000ca040668003ba1
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881632172220) c2111tll c2111tlr
noncomputable def c2111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3eb3302000c01dd4da28555f57dd019557d5f75a8555f57dd00000194c080650df57dd6a1437d5f75a8500037dd8a2357d6e8406500037dd8a14000df762850df57dd
noncomputable def c2111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a88beaf4578a22fabd15e288806f457019a01bd15da88806f457019afabd15c066800040f6a22000103ccd43eb7546335001dd51911400775464450fadd51a288800040f
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 871068982) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823437970337) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa8df57d5e01bc0018000), (unpackWindows 7 3 5 0x11445a8880cd445066a00030000), c2111t⟩
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tll.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlr.values = true := by
  decide +kernel
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881632172220) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trl.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trr.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 871068982) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823437970337) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 1286711497
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c20f380f100c303003f0cf1
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 1289767497
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce303c3c200380ce03c4cf100c303003f0002
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 1420967497
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c3f303103c703c00c303000f00fc
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf38c03303cfc233083c2cf083ce
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 2060967497
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c40f1c3c40fc00c303000f30fc
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cf00f303c3cecf08fc2333b3ce
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 1299367497
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0fce0c03c03c2033c43ff100f3800f1003f00cfc30fc00030300c00f3033fc030f1
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 1366567497
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1494567497
noncomputable def c2118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333ccfc003cc0f00f0c3c033000c3030ccc03f0
noncomputable def c2118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4f3103c70f130c4331c3f03fccff3331
noncomputable def c2118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2118tll c2118tlr
noncomputable def c2118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ecc383c2cf08fc2030b0c23fc7002cc08cc2
noncomputable def c2118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cfc3303cf0f300cf03c3383cecf38cc3
noncomputable def c2118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2118trl c2118trr
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2118t⟩
theorem c2118tll_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tll.values = true := by
  decide +kernel
theorem c2118tlr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tlr.values = true := by
  decide +kernel
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2118tll c2118tlr (by decide +kernel) c2118tll_closed c2118tlr_closed
theorem c2118trl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118trl.values = true := by
  decide +kernel
theorem c2118trr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118trr.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2118trl c2118trr (by decide +kernel) c2118trl_closed c2118trr_closed
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1558567497
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f30fc0cf003cc0f333c0fc00f0c3c033000c3030ccc33f0
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33083c2030b3f13fc70c233c40f1c3c7331cff03313cc43f1
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2119tll c2119tlr
noncomputable def c2119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc33c0c303cc0c0c3c00f3ce000f0ce3f080ce0f38c03
noncomputable def c2119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcf0cfc3c03cf0f
noncomputable def c2119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2119trl c2119trr
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119trl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trl.values = true := by
  decide +kernel
theorem c2119trr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trr.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2119trl c2119trr (by decide +kernel) c2119trl_closed c2119trr_closed
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 1686567497
noncomputable def c2120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2120tll c2120tlr
noncomputable def c2120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cfc3300cf03330cc0f
noncomputable def c2120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2120trl c2120trr
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2120t⟩
theorem c2120tll_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tll.values = true := by
  decide +kernel
theorem c2120tlr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tlr.values = true := by
  decide +kernel
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2120tll c2120tlr (by decide +kernel) c2120tll_closed c2120tlr_closed
theorem c2120trl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trl.values = true := by
  decide +kernel
theorem c2120trr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trr.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2120trl c2120trr (by decide +kernel) c2120trl_closed c2120trr_closed
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1814567497
noncomputable def c2121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3103c70f130c4331cff0031c0c7331
noncomputable def c2121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2121tll c2121tlr
noncomputable def c2121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e033800ec03830e0f0b3c2030b0c23308fc2
noncomputable def c2121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf3c0ccc30f3b3ce300cfc3
noncomputable def c2121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2121trl c2121trr
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2121t⟩
theorem c2121tll_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tll.values = true := by
  decide +kernel
theorem c2121tlr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tlr.values = true := by
  decide +kernel
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2121tll c2121tlr (by decide +kernel) c2121tll_closed c2121tlr_closed
theorem c2121trl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trl.values = true := by
  decide +kernel
theorem c2121trr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trr.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2121trl c2121trr (by decide +kernel) c2121trl_closed c2121trr_closed
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1878567497
noncomputable def c2122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c0cf03f0cfc003cccc00f000c30300cc30f0
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4f3103c70f1cff033103f30fc0ff3331
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c2122tll c2122tlr
noncomputable def c2122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf38fc2033b0ce33083c23fc40c2c30b3c2
noncomputable def c2122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c30fcc3cf0f003f00f3c0ccc33f0cc0f
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2122t⟩
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tll.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tlr.values = true := by
  decide +kernel
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122trl.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122trr.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 2198567497
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653020000000ca040000f2ea9901a2000f2c4003000389400000000600d1600001808de400016300030f2e8d4
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x346e000e59c068800060f01a201e6eee4b48000483000c01e5d1929480004835a52000120ef258000483
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106779394) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cb80018000), (unpackWindows 9 3 5 0x1a378de40346f25c9695a5294a40030000), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106779394) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 2326567497
noncomputable def c2124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2124tll c2124tlr
noncomputable def c2124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c2124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2124trl c2124trr
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2124t⟩
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tll.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tlr.values = true := by
  decide +kernel
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124trl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124trl.values = true := by
  decide +kernel
theorem c2124trr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124trr.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2124trl c2124trr (by decide +kernel) c2124trl_closed c2124trr_closed
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 2454567497
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333cff330ccf3333ccc0f
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 2518567497
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3cecf38c333f080ce33083c2cf0b0ce
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf3fccc0f3c3f0cf
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 1305767497
noncomputable def c2127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x436c01d66a00034df36bc002001d66a0cdb566f9a8436d59be6a0cdb00759a8436cf9be6a00083e6f9a8336cf9be6a10d4000018000000000600cd40000180000c000da50008566f9a8
noncomputable def c2127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66cdf37d96a1b37cdf640004df37c1019a000ea85a868003aa100003acdf04cd400036d44350000db50cd40eb36bc435137cdaf00030eb36bc43503acdaf00000003281
noncomputable def c2127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881623774908) c2127tll c2127tlr
noncomputable def c2127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcd43e6f5364350f9bd4d9a868eaab226a1b37aac880668eaab22000cf9bd4d80004dea81a00003aaa0680003e6f3026a1a3acdf640000065302000159bcc08066cdeab22
noncomputable def c2127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66807544f6a1a01d513c066d66f44f019af9bd13da86be6f44f6a1b59bd13d0d40075536019a000103c0030075536335159bd4d90d4566f536335001d54d9a86800040f
noncomputable def c2127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 895939894) c2127trl c2127trr
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27530049497) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d4759cdf3acdef9bc0018000), (unpackWindows 6 3 5 0x1a8680cd435066a00030000), c2127t⟩
theorem c2127tll_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tll.values = true := by
  decide +kernel
theorem c2127tlr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tlr.values = true := by
  decide +kernel
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881623774908) c2127tll c2127tlr (by decide +kernel) c2127tll_closed c2127tlr_closed
theorem c2127trl_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trl.values = true := by
  decide +kernel
theorem c2127trr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127trr.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 895939894) c2127trl c2127trr (by decide +kernel) c2127trl_closed c2127trr_closed
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 2) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27530049497) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 1436967497
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f1c0c40f133c70fc0ff303c00c303003f33fc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcc0cf03303f3ce300cfc20f0b3c20f38303
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 1692967497
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cff0003f00cfc330c0cf30000c0c030030c0c3f0
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f03c0c300f0f03c03ce0f3c43ff100f080fce
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 2076967497
noncomputable def c2130tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00fcc3f03f000c303003c303c
noncomputable def c2130tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1f0c40f1c3c7cf1
noncomputable def c2130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2130tll c2130tlr
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f30f333cc0fccccf330c3cc33cf38fce33383c2cf08fc20f38333
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2130t⟩
theorem c2130tll_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tll.values = true := by
  decide +kernel
theorem c2130tlr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tlr.values = true := by
  decide +kernel
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2130tll c2130tlr (by decide +kernel) c2130tll_closed c2130tlr_closed
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 2332967497
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfc333f0cf3c003f0c0fc30fc0cff0000c0c030033c0c03c
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0803f10ffc73ff1003c430f130ff00ffc33ff330f1
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff30c03c3f33cfccf33f333f3b303300f38c3ce03f380f33
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc33c3ccf0fc3f3f0f0c33f3ccf
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 2396967497
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0f330c03c03ce0ffc403c203f3830f1033f000f133fc00030300c0c3f0003f00cf1
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 2) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 1315367497
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3ff83c20ffbffe33c7cfc03c40fc00c303033f3cf1
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 1318591497
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c4c0dc3f0c3100c303003f00f1
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f83fecffb03e0f0b3c23f080fe
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1318599497
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcffb00f3f083c2cf083fe33c40f1c3c40fc00c3030c3f0ccd
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1318631497
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c20cf83fe03c4cf100c303003f0ccd
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1318663497
noncomputable def c2137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7c3100c303003f00f1
noncomputable def c2137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cffefffbcfef3f43c233f83fe
noncomputable def c2137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2137tl c2137tr
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137tl_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tl.values = true := by
  decide +kernel
theorem c2137tr_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137tr.values = true := by
  decide +kernel
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2137tl c2137tr (by decide +kernel) c2137tl_closed c2137tr_closed
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1318671497
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003f00f1
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1318679497
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3ff83c20ffbffe33f4cf1f3c40fc00c303003c7cfd
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1318703497
noncomputable def c2140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040000df7a99000c37ddb50cd95df78bc946577de2f00035df76d4336437de2f0cd900038bc9464000e2f2514000018000000000600cd40000180000c000da525190df78bc
noncomputable def c2140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23288df7cc9019b77df3240668df7cc93364fbbeeb65193eefbad6ca237df324cd9006fbad946401beeb63288003ca1019a000f285b288003ca1000c01beeb40033eefbad
noncomputable def c2140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98531993) c2140tll c2140tlr
noncomputable def c2140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ef5302000c01e56da325ddf77e5019777ddf95b25ddf77e500000194c080658df77e56c9637ddf95b2580037e58ca377df32406580037e58c96000df963258df77e5
noncomputable def c2140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b28beef95f8ca2fbbe57e328806f95f019a01be57db28806f95f019afbbe57c066800040f6ca2000103ccd93ef95c6336401e571a51900795c69464fbe571a328800040f
noncomputable def c2140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 871339446) c2140trl c2140trr
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1866396040393) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2efb8df77dde01bc0018000), (unpackWindows 7 3 5 0x128c8cd946516ca203340030000), c2140t⟩
theorem c2140tll_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tll.values = true := by
  decide +kernel
theorem c2140tlr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tlr.values = true := by
  decide +kernel
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98531993) c2140tll c2140tlr (by decide +kernel) c2140tll_closed c2140tlr_closed
theorem c2140trl_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140trl.values = true := by
  decide +kernel
theorem c2140trr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140trr.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 871339446) c2140trl c2140trr (by decide +kernel) c2140trl_closed c2140trr_closed
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1866396040393) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1318711497
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33f43c20ff80f100c303003f0cf1
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1318719497
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c20ff8c0f03c4cf100c303003f0cfd
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 1321767497
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f3ffbffef3fbc3e33f83fef008cf1f3c40fc00c303003c43c2
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 1452967497
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03303c3fe0f0b3c23f0b3fe
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 2092967497
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2c3c4cf1f3c70fcf0c703c00c303003f00f1
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30ccc0ff03f3fe3ffbcfeff08cfe0ffbffe
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 1459367497
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001b7d4a064b4000028100003dbea60d16007bbbcc4500000a0711c0000894000c000e251979000058c00000000600d16000018092f000022500036df5894
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a23dbd95e2cb800396f5e22000100e388800040301a2000183e3888005c22000c01edf1af258005c2200000194c080003ea53025e22001708af258000403
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28051520945) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7bdbea3dbc0018000), (unpackWindows 11 3 5 0x188e24bc459765e51c4578880d13459792c0030000), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 2) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28051520945) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 1587367497
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a2000f2c4d160079bbc0000000ca0400065f5281000c000e25000365f589400000000600d16000018065e400016300000f2fa98
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22cb8003967bc96000100c068800060f01a23cbd95d68400004030000fa94c0800300797c64210000100e4b40000403
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x79cbea3cbc0018000), (unpackWindows 10 3 5 0x22cbb2f201a268b2f25c9685a1084200030000), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 2) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 1715367497
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0599a00087ac66680069ef0d36007dcc4000c000e650003763799400000000600d360000180666800016300000fb1b98
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b32000e9df3478000d2301a63ec597f3478000d6b000c01f633b345800040301a6000fac4000006530200011b94c08069800060f
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 123957889) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7dec6e3ec40018000), (unpackWindows 6 3 5 0x26ccb33401a669b00030000), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 123957889) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 2099367497
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa2d20000a075348000281a3f402f5f3199a00bd7ac34d801ff3134fd00bd7cc000df8de6534fd0000994000c000e65199a000058c00000000600d360000180a3f400026500000ff1b98
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7e9e00175de6cc8003a7f01a63fc597dfa9800048301a6000183f3478005d77000c01fe33b3458005ea67ea60017a9800000653020001f8dca040698003fb100011b94c0b3458000483
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3ffe371fe200140018000), (unpackWindows 12 3 5 0xd3f547ea6ccb3347ea6034dfa7e68f34d99a2c0030000), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 2227367497
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1a2000f2c4d160079bbc0000000ca0400065f5281000c000e25000365f589400000000600d16000018065e400016300000f2fa98
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22cb8003967bc96000120c068800060f01a23cbd95d69480004830000fa94c0800300797c64a52000120e4b48000483
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x79cbea3cbc0018000), (unpackWindows 10 3 5 0x22cbb2f201a268b2f25c9695a5294a40030000), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 2) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 2547367497
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75f728101a6000fac4d36007dcbca42000036933480000da40000000ca0400375f799400003ebee6199a000058c00000000600d360000180000c000e6521080000da4
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcd2000261be6cc8003a7701a63ebd97e108000986fa42000261be90d800048301a6000183f34580004830000fb94c08003007d7ce8436000120d99a000982f
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7debee3ebc0018000), (unpackWindows 9 3 5 0x4d996668034f3485210842069b00030000), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 1334567497
noncomputable def c2152tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8360000db300032e6b6bc3360000db30003000369400000000600cd40000180835000006000030e6b6bc
noncomputable def c2152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c1a000e6840002e6b799019a000e6840000003281836039adb30cd82e6b6cc8360b9adb300000e6b799
noncomputable def c2152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 882630899404) c2152tll c2152tlr
noncomputable def c2152trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x836001cd6d800300735b6336001cd6d800000653026c1a39ae704066ae6b9c16c1ab9ae7040004d6f302
noncomputable def c2152trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c1b35ce0bdb06807382f019b35ce0bdb06800040f336135cd6da0d84d735b6019a000103c066807382f
noncomputable def c2152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886519222) c2152trl c2152trr
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27529755073) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 6 3 5 0x20d819b06c1a03340030000), c2152t⟩
theorem c2152tll_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tll.values = true := by
  decide +kernel
theorem c2152tlr_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tlr.values = true := by
  decide +kernel
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 882630899404) c2152tll c2152tlr (by decide +kernel) c2152tll_closed c2152tlr_closed
theorem c2152trl_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152trl.values = true := by
  decide +kernel
theorem c2152trr_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152trr.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886519222) c2152trl c2152trr (by decide +kernel) c2152trl_closed c2152trr_closed
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27529755073) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 1465767497
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73fcc0c40f103f30fc00c3030c0f03fc
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc03303cccf3f083fe33083c2cf0b3fe
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 2105767497
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c73fcf0c40f103f30fc00c3030c0f03fc
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc33303cccf33f83fe0f0b3c23f0b3fe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 1724967497
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c400fc033f0c3f0000c0c03003cc0cff0
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0fc30c03c03fe033c43ff100f080ffe
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 2364967497
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c2cc3c40ff1003c40ffc33ff030f100ff000fc303f00ff0000c0c030300f0c3fc
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3c30cfcc33f33cf0c03c3ff3cffcf303300ff8c3fe03fcf300f
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 2627367497
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c40fc00c3030c0f30fc
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3ce300cfc233083c2cf083ce
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 2633767497
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f3b3ce300c00e0f0b3c23f080ce
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
