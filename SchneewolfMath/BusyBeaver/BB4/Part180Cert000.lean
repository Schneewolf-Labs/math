import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c0M : Machine 4 := unpackMachine4 1079053257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb03303343cd300803103c400c00c0cf0033000d
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1208653257
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc330f34c3230f80f100340cc00c000c00c40cd
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1079053277
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe00cc03e0f3400230f80f10fc400c00c00f003300cd
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1208653277
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe30ccc3e00c803e03f83f103340cc00c000c03c43cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1207373297
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f300ccc3e3cf833303080f1033400c00c03300c303c2
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1079053457
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f1c3f0c31c3c403cc0f0cf000c3030f3c00fc
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fb033ff37c0230f83cdcf34ccd03370cdf334fcd
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 10295853457
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30f80f100c003c30c40cd
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 23095853457
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c0d0fc70f133c73f130c40fcc3f003c00c3030c0f00f1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe30ff0fef0f80fe33f8fcdf0083cdc334ccdcf34c3e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 1208653457
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0334cf103c70f1f3c40fcc3f003c00c3030c0f0c31
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330fbc3e33f8fcdff343cd3337ccdcf37c32
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 10297453457
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf13fc40f1cff0c313cc70f1
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc8fcd03370cd3337c32
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333ff3e0cfb33e3cfbcfe
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 23097453457
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30373f13fc4cf103c70f10fc73fcc3f03fcc0f0030c0c003c03f0c31
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3ffbffe0ff8cfef3fb3fe30f8fcdf0c83cdc334ccdcf37c3e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1079053477
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c3e03f00f100c0cf000f00cd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1208653477
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe03c40cd00c003c03f03cd
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 183853577
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030308c3e03c403000f00cd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 8311061217
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3ec00cc0300340cd00c003103c4c02
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 21111061217
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c03f33f8c0230fb00303343f1003403100c00f003c43cd
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 1079061217
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c3e03c400d00c0cf000c40cd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8951061217
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc23008f02033400d0c343cd03c40310cc433000c0c303cc03f1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03f3f33fcf30fc3cf033cccccfe30f8f3e3ff8cf3
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 21751061217
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0cccf333f8c0230f8ffe03343f1003403100c03f003c43cd
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 823381597
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c70f1003403100c003cc0f3031
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333ccc3e03370cd30080f3
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 1) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 440661537
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c80cd0f34c3e0fc403103c4c3c00c03f003f000d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 440661577
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef00cc3e0f34c3203f83f1003403100c0c3c03c40cd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 1080661357
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0cd30c8c3e03c400d00c0ccc00c430d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 1080661377
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf8f0330c0f80ccd0c0c8033e00c340cf1000340031000c030cc003c400cd
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1080661537
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffe30c80cd0f34c3e0fc403103c4cfc00c03f00ff000d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 1080661557
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8c3e03c400d00c0cfc00c40cd
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 1080661577
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333f8c3230f83fe03343f1003403100c0cfc03c43cd
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 1208661217
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe00340cd00c003103c43cd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 824981397
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cf1f3c400d00c40f100c00ccc3330f1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf3330c8c3ec334ccdf337c3e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 824981597
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03403100c00fcc3f00f1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3e3337ccd30c83f3
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 2615397577
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e003ccc23c080c230f80cd0cc40f10cf00300cc003c00c4c02
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 2616997337
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c303e0333430320ccf800f1033c400cc000c00330000c400cd
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 2) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 2616997537
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3c303e03f3430320cff800f103fc400fc000c003f0000c400cd
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 2) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 2681317217
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf33f8c3e03f80030f3400d03340f100c00310fc4c32
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 3321317217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf00cc00f03f8c3230f8cfe03343f1003403100c0c3003c43cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 15415397397
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c0c0c30c40cd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 15415397537
noncomputable def c36tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcccfc0303ccc0f0c3f0000c003f0c0fc033f0
noncomputable def c36tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff103fc70ff133fc400f1303f03031cc0c700f1
noncomputable def c36tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c36tll c36tlr
noncomputable def c36trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcdc3f34cfcd0ff3730cd0033700cd0c3340fcd
noncomputable def c36trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff300fc03ffc0ffcf3fe0c0f833feccff8003f
noncomputable def c36tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c36trl c36trr
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c36t⟩
theorem c36tll_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tll.values = true := by
  decide +kernel
theorem c36tlr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tlr.values = true := by
  decide +kernel
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c36tll c36tlr (by decide +kernel) c36tll_closed c36tlr_closed
theorem c36trl_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trl.values = true := by
  decide +kernel
theorem c36trr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36trr.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 2) c36tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c36trl c36trr (by decide +kernel) c36trl_closed c36trr_closed
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 2) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 15416997337
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f31003c43c310ff3030310ccc430cc0f330030c000c00c3003c3033cc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f3ffc8303e0f0f8f0f23f3c8f3323c0c8fc323fcc8f3f2
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 2) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 2) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 15416997377
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cdcf3c40cf10f3c400cd0c3c73031003c730cc000c030cc0c0c730f1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f0ccf8f33e300fcf03e00cf8f0320f3373ccd0c0f8c33e
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 2) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 2) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 15416997397
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cffc3ef0c8c3e00ff0cd33c40cd03c40303330c31c3c4ccd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 15416997577
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cd0ffc73ff1003373031003c730fc000c030fc0c0c40ff1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc3ff3cff8003f300fc03fe30ff8f0320ff373fcd0c0f833fe
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 2) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 2) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 15416997597
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00ffc3230fb03fc3370f10334c3100c0cfc03c4ccd
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 15481317217
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc00c03f30fb3cdf0c8cfec334c0d03340f100c0c31c3c43cd
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 16121317217
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03300fcc3ecf37c3233fb0cd30340cd03c403030c0c31c3c43cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 118621297
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f800333080cdc337cc203c4f31fcc433100c300cccc70f1
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 182621297
noncomputable def c45tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x592d6b8b89364b5ae2e0b59016b8b8016405ae2e24d9016b8b8b66405ae2e24d9000b8b82d64002e2e00590000b2c0000000060105300001800164002e2e2d99000b8b8
noncomputable def c45tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59396e8b895900000a04059016e8b82d64b72e2e2d992dcb8b80164b5ba2e2d99396b8b80164b72e2e24d9396b8b8b664b5ae2e0059396b8b82d64e5ae2e24d92dcb8b8
noncomputable def c45tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779852626104) c45tlll c45tllr
noncomputable def c45tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2adceac9000a05c6b24b2b2dceca10000b739c56c828003a990164b5b9cd6564016e7150000b5b9c5400039ce281000005b8a040002dce2810000002dc54000396e715
noncomputable def c45tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c82800b755000a05add5656cb971ac92c9ae5c6b2405ab971ac9000ab746b2405aad71ac995b2b5c6b24002ad71ac9016a05c6b2656c8171ac92c9ab5c6b24002b971ac9
noncomputable def c45tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766250523337) c45tlrl c45tlrr
noncomputable def c45tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c45tll c45tlr
noncomputable def c45trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ad6e7550164b739b6656cb96b7552c9ae5add5405ab96b755000ab72dd5405aad6b75595b2b5add54002ad6b755016a05add5656c816b7552c9ab5add54002b96b755
noncomputable def c45trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x256cad6e93a000ae5ba4e8b26ad6e93a95b205ba4e8002ad6e93a016ab5ba4e8002816e93a2c9a05ba4e905a800058eb20a0000c08002800058e000a002e4e805a816e93a
noncomputable def c45trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767504607077) c45trll c45trlr
noncomputable def c45trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5aad6b5c6936ab5ad718b5a816b5c6016a05ad71a4da816b5c6b66a05ad71a4da800b5c62d6a002d718002adce93a016ae5ba4ea56cb96e93a016a002d71ad9a800b5c6
noncomputable def c45trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ab96e5c62cac000100c05a816e5c62d6ab72d71ad9aadcb5c6016ab5b971ad9ab96b5c6016ab72d71a4dab96b5c6b66ab5ad71805ab96b5c62d6ae5ad71a4daadcb5c6
noncomputable def c45trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780255278534) c45trrl c45trrr
noncomputable def c45tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766309230906) c45trl c45trr
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766250497877) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 9 3 5 0x4ad92cac02d4059164d959164140028000), c45t⟩
theorem c45tlll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlll.values = true := by
  decide +kernel
theorem c45tllr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tllr.values = true := by
  decide +kernel
theorem c45tll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779852626104) c45tlll c45tllr (by decide +kernel) c45tlll_closed c45tllr_closed
theorem c45tlrl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlrl.values = true := by
  decide +kernel
theorem c45tlrr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlrr.values = true := by
  decide +kernel
theorem c45tlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766250523337) c45tlrl c45tlrr (by decide +kernel) c45tlrl_closed c45tlrr_closed
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c45tll c45tlr (by decide +kernel) c45tll_closed c45tlr_closed
theorem c45trll_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trll.values = true := by
  decide +kernel
theorem c45trlr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trlr.values = true := by
  decide +kernel
theorem c45trl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767504607077) c45trll c45trlr (by decide +kernel) c45trll_closed c45trlr_closed
theorem c45trrl_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trrl.values = true := by
  decide +kernel
theorem c45trrr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trrr.values = true := by
  decide +kernel
theorem c45trr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780255278534) c45trrl c45trrr (by decide +kernel) c45trrl_closed c45trrr_closed
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 2) c45tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766309230906) c45trl c45trr (by decide +kernel) c45trl_closed c45trr_closed
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 2) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766250497877) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 246621297
noncomputable def c46t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f308c3e00080cdc334cc203c4f31fcc433100c300cccc70f1
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  decide +kernel
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 310621297
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f800333080cdc337cc203c4f31fcc433100c300cccc70f1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 438621297
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff100c3430f100cc400f10cfc4cff030030c0f0000c0c03030fc00c31
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffec000cf0fe0c0f8f03e3cff833020fc0833cd0033430cd0ff3430c2
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 2) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 2) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 502621297
noncomputable def c49tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16094a5ec005801297b02ce004a5ec005800097b0000000006020bb000018001600002890b3800097b0
noncomputable def c49tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04058252c7b00160c4b1ec0b3825897b00160c4a5ec0b3831297b001609625ec0058012c7b0
noncomputable def c49tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770985596848) c49tlll c49tllr
noncomputable def c49tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c160025934059b12f9c1000a963e704059a52f9c1016604be704002a52f9c1000ac4be704002a58c9c100009631854058012c62d000094b1854000258c2810000c630a0400000096150000c4b1854002812f9c1
noncomputable def c49tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1229441) c49tll c49tlr
noncomputable def c49trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1600019744002a58964d000a94b1934002b12964d016604a5934002a52964d016694a5934059b12964d
noncomputable def c49trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16694b20c8059812c832000a94b20c80028009832000a000123a0b9800048e2c160002c68002812c832
noncomputable def c49trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757390653913) c49trll c49trlr
noncomputable def c49trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c280000c0c059a52c4be0166c4b12f8b39a5894be2ce6c4a52f8059a5894be016604b12f8b39a5294be2ce604a52f8059a5294be2ce600252f8059b12c832000a96320c805980094be016604a52f8059b1294be
noncomputable def c49tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722651186) c49trl c49trr
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672306765) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x12c6312c4a5804b12c4b1294a5204a40048000), (unpackWindows 5 3 5 0xb30160582c0028000), c49t⟩
theorem c49tlll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlll.values = true := by
  decide +kernel
theorem c49tllr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tllr.values = true := by
  decide +kernel
theorem c49tll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770985596848) c49tlll c49tllr (by decide +kernel) c49tlll_closed c49tllr_closed
theorem c49tlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tlr.values = true := by
  decide +kernel
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1229441) c49tll c49tlr (by decide +kernel) c49tll_closed c49tlr_closed
theorem c49trll_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trll.values = true := by
  decide +kernel
theorem c49trlr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trlr.values = true := by
  decide +kernel
theorem c49trl_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757390653913) c49trll c49trlr (by decide +kernel) c49trll_closed c49trlr_closed
theorem c49trr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49trr.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 2) c49tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722651186) c49trl c49trr (by decide +kernel) c49trl_closed c49trr_closed
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 2) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672306765) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 566621297
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc230fb002c334002330b0f1fcc40f1ccc4030c0303313cc40cd
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 758621297
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f308c3ec3370f10334cc2fcc73313cc700c00c0c300cc40f1
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 822621297
noncomputable def c52tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x164e5ae2e0b59016b8b80164b5ae2e0b592d6b8b80164002e2e0b59000b8b800000000601253000018001640002cb0059016b8b8
noncomputable def c52tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x256480002819364b5ba2e0059396e8b89364e5ba2e24d9016e8b80164b72e2e0b592dcb8b8016405ba2e00592d6e8b8
noncomputable def c52tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779865209016) c52tlll c52tllr
noncomputable def c52tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c928003a990000b5b9c54000396e7150000b739c54000000b715000005b8a040002dce2810000e738a06564816e715
noncomputable def c52tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2add1ac9016ab5c6b24002b971ac9016ae5c6b2405a8171ac90164e5b9cd4002adceac9000a05c6b24002ad71ac9
noncomputable def c52tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767505001509) c52tlrl c52tlrr
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c52tll c52tlr
noncomputable def c52trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5b9d5405ab96b755000ab72dd54b26adcb755000ab5add5405aad6b755b24a002dd54002816b755016a05add54002b96b755
noncomputable def c52trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b96e93a016a05ba4e8002ad6e93a016ab5ba4e8002800b93ab24a0000c08002800058e496a0001638002816e93a
noncomputable def c52trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23951410905) c52trll c52trlr
noncomputable def c52trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5ab96b5c6016ab5ad718b5aad6b5c6016ae5ad71805a816b5c6000ab73a4e805a800b5c62d6a002d718b5a816b5c6
noncomputable def c52trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb2b0000483016ae5b971a4dab96e5c62c9ab73a58805aad6e5c62d6ab72d71805a816e5c6936a05b971a4daad6e5c6
noncomputable def c52trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24341427654) c52trrl c52trrr
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24353630522) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766297053897) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 8 3 5 0x2cac02d4059164d959364940028000), c52t⟩
theorem c52tlll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlll.values = true := by
  decide +kernel
theorem c52tllr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tllr.values = true := by
  decide +kernel
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779865209016) c52tlll c52tllr (by decide +kernel) c52tlll_closed c52tllr_closed
theorem c52tlrl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlrl.values = true := by
  decide +kernel
theorem c52tlrr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlrr.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767505001509) c52tlrl c52tlrr (by decide +kernel) c52tlrl_closed c52tlrr_closed
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trll.values = true := by
  decide +kernel
theorem c52trlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trlr.values = true := by
  decide +kernel
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23951410905) c52trll c52trlr (by decide +kernel) c52trll_closed c52trlr_closed
theorem c52trrl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trrl.values = true := by
  decide +kernel
theorem c52trrr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trrr.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24341427654) c52trrl c52trrr (by decide +kernel) c52trrl_closed c52trrr_closed
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24353630522) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766297053897) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 886621297
noncomputable def c53tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x592d6b8b89364b5ae2e0059016b8b8936405ae2e0b59016b8b80164002e2e24d9000b8b800000000602c93000018001640002cb0b59000b8b8
noncomputable def c53tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04059016e8b80164b5ba2e0059396e8b80164b72e2e24d92dcb8b80164e5ae2e24d9396b8b82d64e5ae2e0b592dcb8b8
noncomputable def c53tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 779852626104) c53tlll c53tllr
noncomputable def c53tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab73ab265648003a992cac05bb0940592d6e7350000b5b9c54000396e7150000b738a0400039ce2810000002dc540002dce715
noncomputable def c53tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9592002dd54b26b971ac9016ae5c6b24002add1ac92c9ab5c6b2405aad71ac92c9a05c6b2405a8171ac9000ab5c6b24002b971ac9
noncomputable def c53tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672602825) c53tlrl c53tlrr
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1499777) c53tll c53tlr
noncomputable def c53trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad6e7550164b761b64b26b96b755016ae5add54002adcb7552c9ab5add5405aad6b7552c9a05add5405a816b755000ab5add54002b96b755
noncomputable def c53trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab73a4e805aad6e93a000ae5ba4e805ab96e93a000a05ba4e805a816e93a000a000163ac9a800058e000a002e4e8002ad6e93a
noncomputable def c53trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2569598403330) c53trll c53trlr
noncomputable def c53trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x936ae5ad71a4daad6b5c62d6ab5ad71805ab96b5c6936a05ad718b5a816b5c6936a002d718b5a800b5c6016a05ad71805aad6b5c6
noncomputable def c53trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cac000120cb26816e9622c9ab5ba588b26b96e962016a05b971805aad6e5c6016ab72d71a4daadcb5c62d6ab72d71805ab96e5c6
noncomputable def c53trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780267861446) c53trrl c53trrr
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293455302) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672577365) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 7 3 5 0x595805a80b22c9b2b240028000), c53t⟩
theorem c53tlll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlll.values = true := by
  decide +kernel
theorem c53tllr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tllr.values = true := by
  decide +kernel
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 779852626104) c53tlll c53tllr (by decide +kernel) c53tlll_closed c53tllr_closed
theorem c53tlrl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlrl.values = true := by
  decide +kernel
theorem c53tlrr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlrr.values = true := by
  decide +kernel
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672602825) c53tlrl c53tlrr (by decide +kernel) c53tlrl_closed c53tlrr_closed
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1499777) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trll_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trll.values = true := by
  decide +kernel
theorem c53trlr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trlr.values = true := by
  decide +kernel
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2569598403330) c53trll c53trlr (by decide +kernel) c53trll_closed c53trlr_closed
theorem c53trrl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trrl.values = true := by
  decide +kernel
theorem c53trrr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trrr.values = true := by
  decide +kernel
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780267861446) c53trrl c53trrr (by decide +kernel) c53trrl_closed c53trrr_closed
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293455302) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672577365) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 950621297
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfcc2c334cc230fb0f1fcc40f1ccc4030c0303313cc40cd
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1078621297
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc40331003c433f133fc0c00c000c0c0f030fc00c31
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00ccf0fe3cff8fffe0fc0830c20033433cd0ff34303e
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1142621297
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f803333080cdc337cc203c4f31fcc433100c300cccc70f1
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1206621297
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c000cc033331
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc230fb0c203370cd0308cc2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 310621397
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c300c0cc4f31
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300cc3ec334cc2f308003
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 438621397
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300ccc230f80030cc40f100c000cc0300cd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 950621397
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333308c3e30cc0f100c300c0cc40cd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 1078621397
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73cc0cc40f1cc300cc00c00f0c0330cc
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccffe30cc33330f8f3e0f34cc23f08cfe
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 118621497
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x160c4b1ec0058012c7b0016094b1ec005825897b00160c4a5ec0b3831297b02ce09625ec005825297b0016004a5ec0b3801297b001600025ec00000000180854c00006000580000aa42ce00025ec0b3825297b0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa963e704002b12f9c10166c4be704002a52f9c1000a04be704059812f9c1016694be704b0a8003b990000c4b1854000258c61500000025854000012c28100009630a04000318c281000094b1854002a58a9c1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa04b20c8059b12c82a000a00260c8059812c82a000a000123a15b800048e016694b20a8058012c555000a9625934002a52c64d000ac4a5934059812964d000a94a5934059a52964d0166c4a5934b0a800965d
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2c2a0000c0c059a52c4be0166c4b12f8b39a5894be2ce6c4a52f8059a5894be016604b12f8b39a5294be2ce604a52f8059a5294be2ce600252f8002b12c832000a96320c805980094be016604a52f8059b1294be
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710068274) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672306765) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x12c6312c4a5804b12c4b1294a5204a40048000), (unpackWindows 5 3 5 0x1615016602c00028000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710068274) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672306765) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 182621497
noncomputable def c63tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x164e5ae2e2f99016b8b80164b5ae2e2f992d6b8b80164002e2e2f99000b8b800000000601053000018001640002eb0059016b8b8
noncomputable def c63tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x257400002812d64b5ba2e0059396e8b82d64e5ba2e0b59016e8b80164b72e2e2f992dcb8b8016405ba2e00592d6e8b8
noncomputable def c63tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270946240696) c63tlll c63tllr
noncomputable def c63tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e828003a990000b5b9c54000396e7150000b739c54000000b715000005b8a040002dce2810000e738a06574016e715
noncomputable def c63tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5aadd1ac9000ae5c6b2657cb971ac9000ab746b24002ad71ac9000ae732b240028171ac995f205c6b2657cad71ac9
noncomputable def c63tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767639219361) c63tlrl c63tlrr
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c63tll c63tlr
noncomputable def c63trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x164b739974002adcb755016ab72dd54002b96e75595f2b5add54002b96b755000a05add5657c816b755000ab5add5657cb96b755
noncomputable def c63trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x257cad6e93a000a05ba4ea57c816e93a000ab5ba4e805aadce932ba0a0000c08002800058e416a0001638002800b93a
noncomputable def c63trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767638824805) c63trll c63trlr
noncomputable def c63trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ab96b5c6be6a05ad71805aad6b5c6be6ab5ad71af9a800b5c695f2e5ba4e8002adce93a016a002d71805a816b5c6
noncomputable def c63trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb2b80004032d6ab5b971805ab96e5c62d6ae5b9718b5a816e5c6016ab72d71af9aadcb5c6016a05b971805aad6e5c6
noncomputable def c63trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271348893126) c63trrl c63trrr
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731310394) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3196126803797) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 8 3 5 0x95f2595c05a80b295d174140028000), c63t⟩
theorem c63tlll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlll.values = true := by
  decide +kernel
theorem c63tllr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tllr.values = true := by
  decide +kernel
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270946240696) c63tlll c63tllr (by decide +kernel) c63tlll_closed c63tllr_closed
theorem c63tlrl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlrl.values = true := by
  decide +kernel
theorem c63tlrr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlrr.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767639219361) c63tlrl c63tlrr (by decide +kernel) c63tlrl_closed c63tlrr_closed
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trll.values = true := by
  decide +kernel
theorem c63trlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trlr.values = true := by
  decide +kernel
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767638824805) c63trll c63trlr (by decide +kernel) c63trll_closed c63trlr_closed
theorem c63trrl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trrl.values = true := by
  decide +kernel
theorem c63trrr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trrr.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271348893126) c63trrl c63trrr (by decide +kernel) c63trrl_closed c63trrr_closed
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731310394) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3196126803797) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 246621497
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03f308c3ec0080cdc334cc203c4f31fcc433100c303cccc70f1
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 310621497
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00fcc2c334cc230fb0f1fcc40f1ccc4030c0f03313cc40cd
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 438621497
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03f308c3ec3370f10334cc2fcc73313cc703c00c003c0cc40f1
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 502621497
noncomputable def c67tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f0f03c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c67tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4cc3c30cf0cf3c33fc3cff0f33c0c3f0f0fc0c03c
noncomputable def c67tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c67tlll c67tllr
noncomputable def c67tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc43cf13f3c433f1003c430f1030c43c3100cc4f0f1
noncomputable def c67tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc34330d03c34cf0d33034030d3ffc4c00d03034c30d
noncomputable def c67tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c67tlrl c67tlrr
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c67tll c67tlr
noncomputable def c67trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0020f0083fcd3ff3430023f33433cd0c334f0cd0f334f3cd
noncomputable def c67trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f8303e3c0fbf03e3fc0830c20cc08f3020fc083cc2
noncomputable def c67trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c67trll c67trlr
noncomputable def c67trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cffbf0fe3f3fbfcfe3fcfbff3eff0f8f33efccf8f0fe
noncomputable def c67trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f30c3cf30f33c3cf00f33033fffbfffecc00f3f03
noncomputable def c67trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c67trrl c67trrr
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c67t⟩
theorem c67tlll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlll.values = true := by
  decide +kernel
theorem c67tllr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tllr.values = true := by
  decide +kernel
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c67tlll c67tllr (by decide +kernel) c67tlll_closed c67tllr_closed
theorem c67tlrl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlrl.values = true := by
  decide +kernel
theorem c67tlrr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlrr.values = true := by
  decide +kernel
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c67tlrl c67tlrr (by decide +kernel) c67tlrl_closed c67tlrr_closed
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trll.values = true := by
  decide +kernel
theorem c67trlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trlr.values = true := by
  decide +kernel
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c67trll c67trlr (by decide +kernel) c67trll_closed c67trlr_closed
theorem c67trrl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trrl.values = true := by
  decide +kernel
theorem c67trrr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trrr.values = true := by
  decide +kernel
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c67trrl c67trrr (by decide +kernel) c67trrl_closed c67trrr_closed
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 566621497
noncomputable def c68tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d03c3433f1003c430f10ffc4c03c030c4c3f0000c0c0f033fc00331
noncomputable def c68tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffecc00cf0fe0c0f8f03e3cff83f020c3083fcd0c33433cd0cc08c03e
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c68t⟩
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  decide +kernel
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 758621497
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x160c4b1ec0b3800037d801609625ec00580d2c7b0016094b1ec00580d297b0016094a5ec00580000aa4000000006021538000180016001a5ec005831297b0
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa34be704002a52f9c12c2a000ec740028eca9c1016601be704000252c6150000c4b1854000318c281000004b0a04000258c28100000025854000258c615
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa00260c80028d2c832016001d9554002800048e016601da0a8002b12964d000a96259340028d2964d000a963e704059806964d000a94a59340028d2c64d
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x166c4b12f8b0a8000383016696252f80598d2c4be016694b12f80598d294be016694a52f8b3980034be000ac4b20c8002a58c832016601a52f8059b1294be
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710068274) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722663873) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x764b18c4b12960d2c4b12c4a52948d2900d200240018000), (unpackWindows 5 3 5 0x1615016602c00028000), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710068274) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722663873) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 822621497
noncomputable def c70tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d64b73a38257480002810164b5ba2e005939cb8b8016405ba2e0059396e8b80164e5ae2e0059016b8b80164b5ae2e00590000bac0000000060125300001800164002e2e00592dcb8b8
noncomputable def c70tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab5c6b24002b971ac9000aec32b26e928003a992caeb73b0940028171ac90000e5b9c56574816e7150000b5b9c5400039ce281000005b8a040002dce2810000002dc540002dce715
noncomputable def c70tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c70tll c70tlr
noncomputable def c70trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ae7624c8002800b93a000a000163805939d865dba4a0000c0925a800058e016ae72dd54002b96b755000ab72dd54002816b755016ae746b26e92800b755000ab5add54002b96e755
noncomputable def c70trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6ab739718b2b8000483016ab5b971805ab9cb5c6016a05b971805ab96e5c6016ae5ad71805a816b5c6016ab5ad718002adce93a000ab5ba4e8002b96e93a016a002d71805aadcb5c6
noncomputable def c70tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672590138) c70trl c70trr
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719133385) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x73b0b739cb72d6e02dce72d6e5b96b5ad605ac0058000), (unpackWindows 7 3 5 0x595c05a80b295d374940028000), c70t⟩
theorem c70tll_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tll.values = true := by
  decide +kernel
theorem c70tlr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tlr.values = true := by
  decide +kernel
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c70tll c70tlr (by decide +kernel) c70tll_closed c70tlr_closed
theorem c70trl_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trl.values = true := by
  decide +kernel
theorem c70trr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70trr.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 2) c70tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672590138) c70trl c70trr (by decide +kernel) c70trl_closed c70trr_closed
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 2) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719133385) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
