import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c71M : Machine 4 := unpackMachine4 886621497
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d64b5ba380b59396e8e00164e5ba2e0059016e8b80164b5ba2e0b59016e8e00164e5ae2e0059016b8b80164b5ae2e00590000bac00000000602e9300001800164002e2e00592dcb8b8
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae5c6b24002add1ac9000a05c6b24b2b816ec25000aec32b24002ad71ac90000b739c540002d6e7150000e5b9c5400039ce281000005b8a040002dce2810000002dc565748003a99
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa002e4e8002816e93aba6a000163a5748000302000a000163805aadd8932000ae5b9d54002adcb755016ab72dd54002ad6b75595d2002dd54002816b755000ae5add540592dd865d
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6ae5b9718b2b80004832d6ab5b9718b5a816e5c6016ab5b971805ab96e5c6016ab72d71805aad6b5c6016ae5ad71805a800b5c6000ae5ba4e8002adce93a016a05ad71805a816e5c6
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 718727482) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24341453513) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7616e7396e5adc05b96e5b96b5ad605ac0058000), (unpackWindows 6 3 5 0xb2b80b501652ba40028000), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 718727482) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24341453513) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 950621497
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330f8c3333080cdc337cc203c4f31fcc433100c303cccc70f1
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1142621497
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8c3333080cdc337cc203c4f31fcc433100c303cccc70f1
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1206621497
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3400f10cfc43ff1300f00c31000c0c3f033fc00331
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0ccf0fe3cff8fffe0c308303e0cf343fcd0fc08c0fe
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 438621597
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330cc3e0334cc23cfb33c0cc703c00c03300cf00f1
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1078621597
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff033103c70fc00c03f0c0f03fc
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ff8cf30fccc3e0f34cc23f08cfe
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1335101217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec03ccc203370cdf30bf3103c733100c03313cc70f1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 2679101217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3ec00ccc2c334c02f30b0f1fcc40f1ccc403000c43313cc40cd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 3319101217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3000c7331
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cd300bcc2
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 3959101217
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30f8003330b0cd000bcc2c3c7f3103c733100c03313cc40cd
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 4599101217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3e00cccc2c334002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 5239101217
noncomputable def c82t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ff30b0cd3308c3ec3c7f3103c733100c03313cc40cd
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  decide +kernel
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 5879101217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f30f803333080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 7735101217
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc230f80f100c0c300cc40cd
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 9079101217
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c31f0c7331
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec00ccc203370cdf00bcc2
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 9719101217
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc4f31fcc7c3100c0c3030c4331
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc203370cdf00bcc2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 10359101217
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3ec00ccc2300bc02f3080cd03c70f13cc40300cc7331fcc70cd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 10999101217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3ec0cccc2c334c02f00bcc2
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 14135101217
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb03f33080cdc337cc203c4f31fcc433100c0c30ccc70f1
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 15479101217
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3ec00ccc2c337c02f30b0f1fcc40f1ccc403030c43313cc40cd
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 16119101217
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c3030c7331
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0cccc203370cdf00bcc2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 16759101217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30fb003330b0cd300bcc2c3c7f3103c733100c03313cc40cd
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 17399101217
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3ec0cccc2c334c02f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 20535101217
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcc3e3308fc2c0fc0f10334ff000c0cf00cc43cd
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 23095101217
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f3308c3e03c40300cc40cd
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 119421297
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc230f80030cc40f100c000c0c300cd
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 759421297
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313c30331ccc430c00c0c30303330c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f330fb03303cccc2c3c40cdc337cc2
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 119421497
noncomputable def c98tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xda392e8a803680002e900da012e8a8036894ba2a00003952694000000006029730000180000004c9a5000025d2694
noncomputable def c98tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ada25c98b80368e4a62e1ada39298b8036897262e00da25298b86b6800262e00da01298b86b6804a62e1ada25298b8
noncomputable def c98tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58518968504) c98tlll c98tllr
noncomputable def c98tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6a52e5356d2e000f26400025ca535000094b94d4000012e2810000000ca04000394a28100009728a040000009715
noncomputable def c98tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xda012e55d001ae4c73440d6b931cd1001a9747344006a531cd1001a972b3440068131cd1035a04c73440d6a531cd1
noncomputable def c98tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59958581) c98tlrl c98tlrr
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1784489700) c98tll c98tlr
noncomputable def c98trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x297c800048e035ae4a5d94006a5c9765000a00012380d6a529765001a04a5d940d68129765001a94a5d94006b929765
noncomputable def c98trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1adc80094c60372e4ba4a8002800993a037200253180dca52e92a000a04ba4a80dc812e92a000a94ba4a8002b92e92a
noncomputable def c98trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710715690) c98trll c98trlr
noncomputable def c98trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdca52e4c603729725319adca5c94c6037204b93180dcb9294c66b7204a53180dca5294c66b7294a5319adcb9294c6
noncomputable def c98trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd6b92ea4b001a94ba92c0d6a52ea4b001ae4ba92c006812ea4b6d2e0000c0c0068009a4b001a972a92c0d6812ea4b
noncomputable def c98trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59249976518) c98trrl c98trrr
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59191235782) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875692787557) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1c97252e025c97292e4b9294a5204a40048000), (unpackWindows 5 3 5 0x3697036806b40068000), c98t⟩
theorem c98tlll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlll.values = true := by
  decide +kernel
theorem c98tllr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tllr.values = true := by
  decide +kernel
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58518968504) c98tlll c98tllr (by decide +kernel) c98tlll_closed c98tllr_closed
theorem c98tlrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrl.values = true := by
  decide +kernel
theorem c98tlrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrr.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59958581) c98tlrl c98tlrr (by decide +kernel) c98tlrl_closed c98tlrr_closed
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1784489700) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trll.values = true := by
  decide +kernel
theorem c98trlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trlr.values = true := by
  decide +kernel
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710715690) c98trll c98trlr (by decide +kernel) c98trll_closed c98trlr_closed
theorem c98trrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrl.values = true := by
  decide +kernel
theorem c98trrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrr.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59249976518) c98trrl c98trrr (by decide +kernel) c98trrl_closed c98trrr_closed
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59191235782) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875692787557) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 759421497
noncomputable def c99tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x36b85463800da8000ba4036a3c2a3800002b1269400000000602b738000180000004c9a500004712694
noncomputable def c99tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x185614d400000097156d6e000f074000470a281036b18c638000000032810000ac28a04000012e281
noncomputable def c99tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58697390304) c99tll c99tlr
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1b18e2b2c006e158acb001aa8e2b2db5b8000383000b18e24a8002800993a001a0026b2c002e15892a036a01e1574002800048e001aa8c71540004638535001a3c2b154006e151c55001b18c7154002aa3892a
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44270901) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118e151c615800f118c5518e1511e1400240018000), (unpackWindows 4 3 5 0x6d6e06d40068000), c99t⟩
theorem c99tll_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tll.values = true := by
  decide +kernel
theorem c99tlr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tlr.values = true := by
  decide +kernel
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58697390304) c99tll c99tlr (by decide +kernel) c99tll_closed c99tlr_closed
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44270901) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 120221297
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb00333c80cdc337cf203c4f31fcc433100c3c0cccc70f1
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 184221297
noncomputable def c101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b6638c6340059ba318d0016747463426d9d1d18d0016638c6340059c68e8d0016601c63400598000b2c000000006010538000180b666000e3426d980718d0
noncomputable def c101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe8d1c5400046347150000002dc56764007471500014751c54000016e2810000ea38a067640000281016718c63426d9c6318d00000000ca04000468e281
noncomputable def c101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669785848016) c101tll c101tlr
noncomputable def c101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cdb18c6934059c68e6d9000ae8c6934b36ba31a4d000b18c6934002d1d1a4d000a38c6934002c68ea4d2cec3a3b284059c6347359db201c6934b368e31a4d
noncomputable def c101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cdb18d26e8b3b0000403000ae8d26e8b36ba349ba000b18d26e8002d1d49ba000a38d26e8002800b9bab20a0000e08002800058e9db201d26e8b368e349ba
noncomputable def c101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771766830949) c101trl c101trr
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3058687818269) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x231a3a341c69475003a4631746238c68e880718d1c002c0018000), (unpackWindows 8 3 5 0x9db259d8059966d9d9164140028000), c101t⟩
theorem c101tll_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tll.values = true := by
  decide +kernel
theorem c101tlr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tlr.values = true := by
  decide +kernel
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669785848016) c101tll c101tlr (by decide +kernel) c101tll_closed c101tlr_closed
theorem c101trl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trl.values = true := by
  decide +kernel
theorem c101trr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101trr.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771766830949) c101trl c101trr (by decide +kernel) c101trl_closed c101trr_closed
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3058687818269) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 248221297
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf230f803203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 312221297
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330f800333c80cdc337cf203c4f31fcc433100c3c0cccc70f1
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 440221297
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc340c3100cc400f13cfc0fff0000c0f0303c3c0f00c
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030fcc830f20c0f83fcd0033430cd0cf343332
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 504221297
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1264985400031f26150000f930a04000012c2810000c930a0400000096150162f7bdf20058c98f7c80162c7bdf200588000a24000000006022bb800018001623931f200000003281
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf7ca2c8b1a0000303000b264a2c8b158000b9a000a00262c8002b1f28b22c56000e574002bdef94501620019744002c98f945016201c98b40028e4c945000ac7be514002800048e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955925) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7c98f9499200e4f7bd8f7c98f1c9800240018000), (unpackWindows 4 3 5 0x16258ac0028000), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955925) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 568221297
noncomputable def c106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc340f0d030340331003c4030d000c4f30c3fc30f00c3ffc3fff03f0300c31
noncomputable def c106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c106tll c106tlr
noncomputable def c106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c833323c0c8ffcd0c0c83c323cf34fccd0cf34f0cd0033430cd0f3343fcd
noncomputable def c106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f0fcfc3f030fc303f3c0fccc3f000c303e0f0f830f20fcc8ff320f3cbcc03
noncomputable def c106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c106trl c106trr
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c106t⟩
theorem c106tll_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tll.values = true := by
  decide +kernel
theorem c106tlr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tlr.values = true := by
  decide +kernel
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c106tll c106tlr (by decide +kernel) c106tll_closed c106tlr_closed
theorem c106trl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trl.values = true := by
  decide +kernel
theorem c106trr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106trr.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c106trl c106trr (by decide +kernel) c106trl_closed c106trr_closed
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 760221297
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3c8c3ec3370f10334cf2fcc73313cc7c0c00c0c300cc40f1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 824221297
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59d1d18d00166e8c63426d9d2348b801663a3a340059c68e8d09b6601d22e26d9ba348b800000000601253800018001660002cb26d9c6348b8
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2764807471500014751c540003a8e28100011a38a04000000b7159d920000a040000003281016748c63400598e918d001671a46340000016e281
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb368e91a4d2cdb1a46934002ba31a4d000b18c6934002d231a4d016748d1cd4002c68ea4d000118d1c56c928003a1d2cec3a3b094002d1d1a4d
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cec000120c002d2349ba2cda3a3a788b36c68e9e2000b47526e8002ba349bab24a0000e08002800058e000a002e6e8002c6349ba
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24110794457) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61032213) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa46918d1d1a51d400e91a44748d2318c62e8c68e8c68e1d1c002c0018000), (unpackWindows 7 3 5 0x59d8059966d9d9364940028000), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24110794457) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61032213) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 888221297
noncomputable def c109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59ba318d0016601c6340059d1d18d0016638c63426d980038d000000000602c93800018001660002cb0059c68e8d0
noncomputable def c109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c5400051d47150000e8d1c54000468e2810000000ca04000016e2810000ea38a04000000b715
noncomputable def c109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c109tll c109tlr
noncomputable def c109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e986d9000a38c6934002ba31a4d000b18c6934b368071a4d2cec01d30940598e34735000b1a3a934002d1d1a4d
noncomputable def c109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cec000120c002c6349ba2cda01d27880028e349ba000a0001638002800b9ba000b47526e8002ba349ba
noncomputable def c109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2707037356930) c109trl c109trr
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2707037370909) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x231a3a341c69475003a4631746238c68e880718d1c002c0018000), (unpackWindows 6 3 5 0xb3b00b32cdb3b240028000), c109t⟩
theorem c109tll_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tll.values = true := by
  decide +kernel
theorem c109tlr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tlr.values = true := by
  decide +kernel
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c109tll c109tlr (by decide +kernel) c109tll_closed c109tlr_closed
theorem c109trl_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trl.values = true := by
  decide +kernel
theorem c109trr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109trr.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 2) c109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2707037356930) c109trl c109trr (by decide +kernel) c109trl_closed c109trr_closed
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 2) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2707037370909) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 952221297
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfcf2c334cf230fb0f1fcc40f1ccc4030f0303313cc40cd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1080221297
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cc30f20c0f83fcd0033433cd0fcc800f1030c403313ffc000303c3c0f3f03c0300f0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 2) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1144221297
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc3000313f030fff03c030f30c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc334f0cd0fc34330d03c3400cd03034f3f13ffc4f0f100cc400f13f3c4030d
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f83c3e0f3c83f320c3c8303e0f0c8ffcd0c0c8f3cd3f33433cd0ff343332
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfcff3f03cfc333f3ccfccf3f00cff3feffffbf0fefccfbff3eff3fbcc33
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261182) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 2) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261182) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 2) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1208221297
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf230f80f100c3c0c0cc40cd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 120221497
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc54985400029f26150000f930a04000012c2810000a930a0400000096150162f7bdf20058b14f7c80162a7bdf200588000aa400000000602353000018001629629f200000003281
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf7ca2c8b1a8000303000ac54a2ca35b800048e000a00262c8002a9f28b22c6a0025974002bdef945016204b1554002b14f9452c6a000ee64002a58a945000aa7be514002800048e
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64955925) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1ef929f262a4f7bd4f7b14f025896280048000), (unpackWindows 4 3 5 0x2c6a02c40028000), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64955925) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 184221497
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59b2318d0016601c6340059b9918d0016638c6342f9980038d000000000601053800018001660002eb0059d1cc8d0
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32347150000002dc5677400747150000e651c54000328e2819dd00000a040000003281000005b8a04000468e281
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c68e65d000a38c6934002b231a4d000b18c693677c8071a4dba0a000e874b3b8e8eca1000b4732934002b991a4d
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3b8000403000a38d26e8002b2349ba000b18d26ea77c80749baba0a0000e08002800058e000a002e6e8002b9949ba
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771901048677) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118d191a0e34732801d2318b2311c62e644038c68ea398002c0018000), (unpackWindows 7 3 5 0x13be4b3b80b39dd174140028000), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771901048677) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 248221497
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf230fb03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 312221497
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00fcf2c334cf230fb0f1fcc40f1ccc4030f0f03313cc40cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 440221497
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030334cf230f833100c0c3cf0f00f1
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 504221497
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34300d030c40331003c4fff03c0f0f0f0000c0f0303cfc00031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fbf0030ccc83f320c3c833cd0ff3400cd00c340f0d0c3343032
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 568221497
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c340331003c4030d3ffc0f03c000c0f0f03cfc00c31
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0030c3c8303e3c0f833320c33433cd0ff343f32
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 760221497
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9615000165498540002a4c2810000000ca04000012c2810000f930a04058d94f7c80162a7bdf200588000aa400000000602353800018001623b29f20058bdef7c8
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bdf28b22c6a0000e0c002d9528b2000a000123800280098b2000aa7ca2c8002a9ef945000af7be5140028eca9450000f7c9854b1a8003b1d000b653e5140588076555
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43984405) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d9ef929f2b2a4f7bd4f7d94f1d9400240018000), (unpackWindows 4 3 5 0x2c6a02c40028000), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43984405) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 824221497
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x61947150000002dc5677480747150000ca38a040000003281000005b8a04000468e281016718c6340059e1918d00166c8c63400598000bac0000000060125380001800166ec323427748000281
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3b8000483000ac8d26e8002c6349ba000a002e6eae928000382000a0001638002e1949ba000b18c6934002e191a4d000ac8c6934b3b8e8ec25000118d1c56e928003a1d000aec32934059d1d865d
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52643605) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x51d88c68c8d30ca00748c62c8c70c88e8e7618002c0018000), (unpackWindows 6 3 5 0xb3b80b39dd374940028000), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52643605) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 888221497
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18651c54000323471500011a38a04000016e2810000ca38a04000000b715016718c6340059e1918d00166c8c63400598000bac00000000602e93800018001674c323400000003281
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb18d26e8b3b8000483000b86526e8002800058e000a002e6e8002b2349ba01663a61974002b231a4d000b18c6934002d30ca4d9dd2000e874b3b8074c25000b86469367748000382
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1d3118d191a619400e918c5918e191a618002c0018000), (unpackWindows 5 3 5 0x167701673ba40028000), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 952221497
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf230f80f100c3c3c0cc40cd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1144221497
noncomputable def c125tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3f0f0fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c125tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0d00334030d0cc340f0d00cc400f13fcf00031030c40c0d
noncomputable def c125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c125tll c125tlr
noncomputable def c125trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc8ffcd0c0c83c320cf34f3cd3c3343ccd3f3343fcd
noncomputable def c125trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc330f3c8303e0f0fbf333
noncomputable def c125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c125trl c125trr
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c125t⟩
theorem c125tll_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tll.values = true := by
  decide +kernel
theorem c125tlr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tlr.values = true := by
  decide +kernel
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c125tll c125tlr (by decide +kernel) c125tll_closed c125tlr_closed
theorem c125trl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trl.values = true := by
  decide +kernel
theorem c125trr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125trr.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c125trl c125trr (by decide +kernel) c125trl_closed c125trr_closed
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1208221497
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cc303e3c3f83f320cf343fcd0c3c80f0d00cc400f13c0f000303cfc0fff0030c400cd
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1400701217
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf343f0d00334f0cd3ffc40c0d3c3c4fcf13cfc4330d
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3efc3f83c3eff0fbf33e0f3c8303e0c0c83c320c3cbf03e
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf00f3f03cf30f3f00cf303fcffbfffe3c00cff03
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1464701217
noncomputable def c128tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb6518540005194615000005b0a04000328c2810000002d854a740000281ec500000a05f1d000018000000000600b1d0000180ec7400006000000003281
noncomputable def c128tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c64b6518f7b192d9463d7c654651ec7b1951947b12c64b6518f5f192d947b1ec64b651ec7b19000b7b12c64002dec5f19000b7b12c64b651ec4b1951947b1
noncomputable def c128tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137014668077) c128tlll c128tllr
noncomputable def c128tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaca32916327b28ca452c7a05b2915f1e816ca45ec7a05b2917b19001963d000a05b2914b19001963d7c6546518f7b19519463d7c6400658f6327816ca45
noncomputable def c128tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f19016c7d17c64ca31f464f8832cec98f620cb3b264f88016ec993e2ca33b263d8b28cec97c7aca32917b1eb28ca450162ca33b24058832cec9
noncomputable def c128tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764154530373) c128tlrl c128tlrr
noncomputable def c128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762710672957) c128tll c128tlr
noncomputable def c128trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8f62002d9f4e8280003828f6346519d4058800b67d93e2002d9f63d8ad94675016346519d4058ad9467593e2000ffa63d88003fe993e2b6519d64f8d194675
noncomputable def c128trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c7ab6522cbb1ead948b2000ab6522ca327ad948b22c7ab6522ca3278000cae000a002e2c9f1f800058e000a0001638b1f800058eec7e000163a327800b8b2
noncomputable def c128trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2371493036930) c128trll c128trlr
noncomputable def c128trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x414e000100e3d880004038c9e05b234a327b28c8d27c7a0002368b1e80198b27c7a00662c9f1ed1948b28c9f46522c8b1ed1948b2ec7b46522cbb1e80198b2
noncomputable def c128trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23d8b28c9538f62000359e3d8816c9530162ca3254e4f8b28c95393e346524cc058816c95393e200034be4f8800b93393e2b6524ce4f8816c953
noncomputable def c128trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756541231) c128trrl c128trrr
noncomputable def c128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 756631730) c128trl c128trr
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756554217) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x668ca2d94651805b00058000), (unpackWindows 17 3 5 0x763d7c7a58f7b193e322c651ec64f880b18c9fd8a0a7420a78a0a74140028000), c128t⟩
theorem c128tlll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlll.values = true := by
  decide +kernel
theorem c128tllr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tllr.values = true := by
  decide +kernel
theorem c128tll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137014668077) c128tlll c128tllr (by decide +kernel) c128tlll_closed c128tllr_closed
theorem c128tlrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrl.values = true := by
  decide +kernel
theorem c128tlrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlrr.values = true := by
  decide +kernel
theorem c128tlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764154530373) c128tlrl c128tlrr (by decide +kernel) c128tlrl_closed c128tlrr_closed
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762710672957) c128tll c128tlr (by decide +kernel) c128tll_closed c128tlr_closed
theorem c128trll_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trll.values = true := by
  decide +kernel
theorem c128trlr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trlr.values = true := by
  decide +kernel
theorem c128trl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2371493036930) c128trll c128trlr (by decide +kernel) c128trll_closed c128trlr_closed
theorem c128trrl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrl.values = true := by
  decide +kernel
theorem c128trrr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trrr.values = true := by
  decide +kernel
theorem c128trr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756541231) c128trrl c128trrr (by decide +kernel) c128trrl_closed c128trrr_closed
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 756631730) c128trl c128trr (by decide +kernel) c128trl_closed c128trr_closed
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756554217) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c129M : Machine 4 := unpackMachine4 1528701217
noncomputable def c129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18b600e872daad803a1cb400280e872d00007439054000390e4152ad803a1cb400000e828100008720a058b9000018000000000600ab900001800000000ca040000007415
noncomputable def c129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62ea08a1cb6aba822872d62d808a1cb6ab6022872d2aea08a1cb58baa1c872daaea8721cb6ab621c872d2ad88721cb58b621c872d2aea8721cb4ab6022872d
noncomputable def c129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706512685) c129tlll c129tllr
noncomputable def c129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16c58003bc90156e4391557558011ab15d57143aac56c58011ab10156000ef25755b90eab10157143aac4055b90eab15b16743aac57559d0eab15b16e43aac56c5c50eab1
noncomputable def c129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62ee0000e398b6000089e5b16001d174002800038e2aee0000e396c580114555d5600451556c5c50e4555d56e439154055c50e4555d571439154055800745d
noncomputable def c129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564904318037) c129tlrl c129tlrr
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22981700273) c129tll c129tlr
noncomputable def c129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18b6450e5a22ad80045688002c50e5a22ad8e4396898b6390e5a22ad91439688ab61d0e5a262d874396898b600075a2000a001d688ab600075a2000a7439688002b90e5a2
noncomputable def c129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62d808a16eaab602285ba2aea87216e98baa1c85baaaea87216eaaba80e85ba62d887216e8aba80e85ba62d803a16eaab600e85ba62ea03a16eaab621c85ba
noncomputable def c129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698122765730) c129trll c129trlr
noncomputable def c129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b16743988d7559d0e6235b16000247d6c580076235d56001d88d8ba80008c6aaea00023198b600008c662ea08a16eaaba82285baaad80002318055800091f
noncomputable def c129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b1608a18ed6c58000947015687218ed6c5a1c863b015608a18ed7558011623015603a18ed755c50e6235d56e43988d6c5c50e6235b16004588d6c580e863b
noncomputable def c129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564904318499) c129trrl c129trrr
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737260242362) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935073278110) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x118a1ce438e870228439003a00038000), (unpackWindows 11 3 5 0x155d58ba9575aad8c5b0ab62eab5b1602ac0028000), c129t⟩
theorem c129tlll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlll.values = true := by
  decide +kernel
theorem c129tllr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tllr.values = true := by
  decide +kernel
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706512685) c129tlll c129tllr (by decide +kernel) c129tlll_closed c129tllr_closed
theorem c129tlrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrl.values = true := by
  decide +kernel
theorem c129tlrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlrr.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564904318037) c129tlrl c129tlrr (by decide +kernel) c129tlrl_closed c129tlrr_closed
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22981700273) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trll_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trll.values = true := by
  decide +kernel
theorem c129trlr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trlr.values = true := by
  decide +kernel
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698122765730) c129trll c129trlr (by decide +kernel) c129trll_closed c129trlr_closed
theorem c129trrl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrl.values = true := by
  decide +kernel
theorem c129trrr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trrr.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564904318499) c129trrl c129trrr (by decide +kernel) c129trrl_closed c129trrr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737260242362) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935073278110) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1592701217
noncomputable def c130tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x390e415000a03a1cb400021c82810000001d0540001d0e41563200000600000000328100000000600ab800001809ae0000060000000e8281
noncomputable def c130tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b600e89b15b1803a26c56c9a1c872d63268721cb4ab600e89b1000a8721cb4ab9a1c872d9ae603a1cb56c980e872d632603a1cb66b9a1c872d
noncomputable def c130tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736990496557) c130tlll c130tllr
noncomputable def c130tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19358003ac15b18000eb058c621c89b10156000eb057358003ac12ad887226c66b621c89b1015687226c5735a1c89b164d687226c56c621c89b1
noncomputable def c130tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1935b90e44d2ad8e4391358c61d0e44d0156e439135735b90e44d2ad874391366b61d0e44d015674391357359d0e44d64d674391356c61d0e44d
noncomputable def c130tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417676993) c130tlrl c130tlrr
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418614705) c130tll c130tlr
noncomputable def c130trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26ba800038e632a0000e398c60007455000a0000e38aba800038e5cd6001d15593580074555b18e4391358c6390e44d0156001d1556c60007455
noncomputable def c130trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b9b90e5a25b26e4396898c99d0e5a2000ae439688ab9b90e5a22ae6743968a6b99d0e5a25b26001d6898c980075a2000a74396896c99d0e5a2
noncomputable def c130trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118754) c130trll c130trlr
noncomputable def c130trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18c61d0e6232ad8e43988d8c600076232ad8743988e6b61d0e6236318000207cab600076230156000207d935800081f5b18000207e6b60007623
noncomputable def c130trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16c621c863b631887218ec055a1c863b5cd687218ed935a1c863b64d603a18ed6c600e863b6318e43988c05580e863b5cd603a18ed8c600e863b
noncomputable def c130trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660255196707) c130trrl c130trrr
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1703417013666) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660255196237) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1c871d0e439003a00038000), (unpackWindows 13 3 5 0x31935b2735ccab9b18c5b1935b0ab6326b5cd602ac0028000), c130t⟩
theorem c130tlll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlll.values = true := by
  decide +kernel
theorem c130tllr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tllr.values = true := by
  decide +kernel
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736990496557) c130tlll c130tllr (by decide +kernel) c130tlll_closed c130tllr_closed
theorem c130tlrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrl.values = true := by
  decide +kernel
theorem c130tlrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlrr.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417676993) c130tlrl c130tlrr (by decide +kernel) c130tlrl_closed c130tlrr_closed
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418614705) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trll.values = true := by
  decide +kernel
theorem c130trlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trlr.values = true := by
  decide +kernel
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118754) c130trll c130trlr (by decide +kernel) c130trll_closed c130trlr_closed
theorem c130trrl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrl.values = true := by
  decide +kernel
theorem c130trrr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trrr.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660255196707) c130trrl c130trrr (by decide +kernel) c130trrl_closed c130trrr_closed
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1703417013666) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660255196237) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1784701217
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c3343c0d0cc343f0d00034300d3f3c4f3f13ffc40c0d
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbff3efc0f83c3eff0f830f20f3c830323cf34ffcd0f0c8303e
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3cff033c03cfc0f3c00cfc03ff3fbf3feffff8f303
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1848701217
noncomputable def c132tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c132tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd3cf343f0d00334f0cd3ffc40c0d3c3c4fcf13cfc4330d
noncomputable def c132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c132tll c132tlr
noncomputable def c132trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3efc3f83c3eff0fbf33e0f3c8303e0c0c83c320c3cbf03e
noncomputable def c132trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf00f3f03cf30f3f00cf303fcffbfffe3c00cff03
noncomputable def c132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c132trl c132trr
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c132t⟩
theorem c132tll_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tll.values = true := by
  decide +kernel
theorem c132tlr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tlr.values = true := by
  decide +kernel
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c132tll c132tlr (by decide +kernel) c132tll_closed c132tlr_closed
theorem c132trl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trl.values = true := by
  decide +kernel
theorem c132trr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132trr.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c132trl c132trr (by decide +kernel) c132trl_closed c132trr_closed
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1912701217
noncomputable def c133tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c133tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331f3fc00031030c7c3f0333c3ccf030fc0cff0
noncomputable def c133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c133tlll c133tllr
noncomputable def c133tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343ff13ffc40c0d3f3c433f10c3c4f0f10f3c4f3f1
noncomputable def c133tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd0f334fccd0cf3430cd03c343f0d00334f0cd
noncomputable def c133tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c133tlrl c133tlrr
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c133tll c133tlr
noncomputable def c133trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f83cf20c0f8f03e0ccc83f323ff3430320f0c830f2
noncomputable def c133trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfeffcf8f0fefc3fbf33e3f0fbfc3e3ccf8ff3e
noncomputable def c133trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c133trll c133trlr
noncomputable def c133trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f30cf3033fc0cf0c3ffff8f0033cffbf3fe3fff8fc03
noncomputable def c133trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0cc3cf30f0fc3c3c0f3ff0c300f3c03cfc0f
noncomputable def c133trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c133trrl c133trrr
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c133t⟩
theorem c133tlll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlll.values = true := by
  decide +kernel
theorem c133tllr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tllr.values = true := by
  decide +kernel
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c133tlll c133tllr (by decide +kernel) c133tlll_closed c133tllr_closed
theorem c133tlrl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlrl.values = true := by
  decide +kernel
theorem c133tlrr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlrr.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c133tlrl c133tlrr (by decide +kernel) c133tlrl_closed c133tlrr_closed
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trll_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trll.values = true := by
  decide +kernel
theorem c133trlr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trlr.values = true := by
  decide +kernel
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c133trll c133trlr (by decide +kernel) c133trll_closed c133trlr_closed
theorem c133trrl_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trrl.values = true := by
  decide +kernel
theorem c133trrr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trrr.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c133trrl c133trrr (by decide +kernel) c133trrl_closed c133trrr_closed
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 2) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 2040701217
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf0ff3c3c0f0f3cc3ff30fc3c3fc30f0cc3f030000c3c030f30c3f330
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0fc34fff13f3c4f3f1030340331003c7fff0fcfc3cff0000c4f0f1
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3efccfbf03e0f3c8303e0f0f830320f0c8f3cd3c334fccd3ff3430f2
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f3fcccf00f3f03cf0333f0cff3fefc3fbfcfeffff8f333
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 2104701217
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b5e74410b56d79d1042d2b5e001d6840001d1041500008b410556d780075a100016820a0400000e828100008820a056da000018000000000600ada00001800000000ca040000007415
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7adb6822cf40568268b3d7ada8822cf5af5cd16835015a8822cf4056da08b3d6bd7045a0d5af580e8835000b045a0d56d7801342d5b5e8b410b4ad7801342d000a03a20d4002cd16835
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745079112749) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b720000e39af5800099e000a0000e3805680074657ada001d194adc800038e2b5e09a1764ad7da085d95b5f6821764ad7a2085d9015a000f345eb68003cd15b5e88217656d782685d9
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb6cd167c37ada000293deb6c1167c37ada03a1f0c056c1167c3015b3459f0daf580136a2015a000287c002a2d06a2000a7441a89af59d106a26bd68b41a8805680e87c3
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119010) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110576298813) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1345a08b001345a074401345a08441003a00038000), (unpackWindows 7 3 5 0xb6bcad7bd6d015ad7ac0028000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745079112749) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119010) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110576298813) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 2168701217
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a4e415000a03a1cb400049c82810000001d0540001d0e4150000000ca0400000e828100000000600ab800001806ae0000060000021c8281
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55ba4e9355b56e93a4d5ab6c9d272d0156743a4d56d59d0e9356ada8749cb4002c9d272d6ada03a1cb4002a1d272d2ada8749cb4ab6c9d272d
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736185190189) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29d0e5a2000ae93968800280075a22ada001d689ab680075a2000a0000e38aba800038e5b56000eb0405580074555b56001d155aba800038e
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55c9d26bb5b572749aed6d580e86bb01568749aed6d5a1d26bb0156000207d6d5800081f6ada7439728ab6ba4e5ca6adae93972805580e86bb
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736214705610) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951246529) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127490e93a4e3a1c03a00038000), (unpackWindows 6 3 5 0x1ab6956d5b5602ac0028000), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736185190189) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736214705610) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951246529) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2232701217
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb2949cb4ab680e8935000a03a1cb40001d0e41500012939054002a25272d00012720a0400000e828100008720a05ad8000018000000000600ab800001800000000ca040000007415
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5b294a4d40558003ac12adb294a4d5ad6a2529350157294a4d56d6ca529352ada894a4d5ad69d129350156894a4d4ab69d129356b5a03a24d40559d129355b5a744a4d56d6a252935
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569408846133) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5a000207cab680076a30156000207c0029d0e5a2000b29396896d6800081f6b6a0000e38002800038e2aea0000e396d680074556b5a000eb0405580074556b5a001d15400280075a2
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b5b2949b2dad6ca526cb6b5a8949b2cab6a2526cb5b5a8949b2cab6ca526cb5b5a7449b2dad680e86cb2ada7449b2c055ca526bb015603a1aec055a2526bb5b5a03a1b2dad69d126cb
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844285830819) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569407908545) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94a48948e894a4e3a1c03a00038000), (unpackWindows 6 3 5 0x1ad6adad2ada02ac0028000), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569408846133) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844285830819) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569407908545) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 2424701217
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f1030c7cff0000c40331f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf34f3cd0f33430cd3c334fccd0fc34330d03c340c0d3cfc4fff100c3400cd
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcfbf0feff0fbf03e0f0fbf33e0f3c83f320c3c83c323ff3430320ccc8303e
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03cf3f33ffccfc0f3c3ccf3333fcccf033fcffbfffe3f0ccfcf3
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261374) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261374) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2680701217
noncomputable def c139tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc6545adec0b192d6b7b0dc64b5adec0b19516b7b0dc64002dec0b19016b7b000000000600a7400001802c64002dec3719016b7b0
noncomputable def c139tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328c2812c6c0000a040000003281000005b0a04b1951947b0dc64ca2dec0b192d947b0dc64b651ec371951947b0
noncomputable def c139tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762678130608) c139tlll c139tllr
noncomputable def c139tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaca32914b1dad6ca45000b45b2914b1dd16ca458d8a05b2876c538003ca10000b651854b1b2d9461500014651854002ad6ca45
noncomputable def c139tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c53800b6650162ca3f3263b8b28fcc90162ca33764058d16fcc98ee205bf324058ad6fcc98ee2b5bf3263b8d16fcc9
noncomputable def c139tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23758044361) c139tlrl c139tlrr
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46613) c139tll c139tlr
noncomputable def c139trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163a3b8b28b6650162b6519b63628000382016345ad9963b8d16b6658ee205ad994058ad6b6658ee2b5ad994058b28b665
noncomputable def c139trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x371c816b5be2c72002d6fb71c800b5be2c7205ad6f8002d1948b2000a002e2c8002ad948b22c76b6522c8b1dd1948b2
noncomputable def c139trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720614983054) c139trll c139trlr
noncomputable def c139trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x371cd1945be2c72b6516fb71cad945be2c7346516f8b1cb28b5bedc72b5ad6f8b1cd16b5bedc7345ad6fb71cb28b5be
noncomputable def c139trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23b8b28c953016345b254e3b8d16c9530162ca3254c058ad6c95301620002cbc058816c9538ee205b254e3b8ad6c953
noncomputable def c139trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3046071337987) c139trrl c139trrr
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763612280254) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23758026341) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa328b651946516c5ad805b1945d16b5ad605ac0058000), (unpackWindows 8 3 5 0x2c7658da3b880b1b14f1b140028000), c139t⟩
theorem c139tlll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlll.values = true := by
  decide +kernel
theorem c139tllr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tllr.values = true := by
  decide +kernel
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762678130608) c139tlll c139tllr (by decide +kernel) c139tlll_closed c139tllr_closed
theorem c139tlrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrl.values = true := by
  decide +kernel
theorem c139tlrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlrr.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23758044361) c139tlrl c139tlrr (by decide +kernel) c139tlrl_closed c139tlrr_closed
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46613) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trll.values = true := by
  decide +kernel
theorem c139trlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trlr.values = true := by
  decide +kernel
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720614983054) c139trll c139trlr (by decide +kernel) c139trll_closed c139trlr_closed
theorem c139trrl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrl.values = true := by
  decide +kernel
theorem c139trrr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trrr.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3046071337987) c139trrl c139trrr (by decide +kernel) c139trrl_closed c139trrr_closed
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763612280254) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23758026341) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 3320701217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb19e28f7e02c6747bdf83719d1ef7e02c66f7bdf80b198def7e0dc6637bdf83719bdef7e02c6601bdf80b1980037e0dc66000df80b198f147b000000000600a7480001802c66fc51ec3719806f7e0
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bdf8a45000a37e2914b1d8df8a45b14e000f0940003f146158d8a01e2874002e28ca4500014651854000628c2810000002d854000016c2812c6c0000a0400000032810000ca30a04b1b0f14615
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786519672800) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800b8b28d8a0000e08002800058e01638a337663b8d1efc4d01638a3f134058bf1466d8ee2f7bf1363b88defc4d0162f7bf1363b8806fc4d000b47e2914058806fc4d016237bf134058d1efc4d
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23b8d1f89d38ee2f7e274c058d1f89d38ee237e274e3b880789d3016237e274c058bdf89d301638a3274ec53800048301620002cbc002bf148b2000a3c522c8b1d8f148b22c76fc522c805880789d3
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 756631730) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763898071621) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xa3f0f7e06fc00787e283c528ca628fa3def7bc6f7806fc518002c0018000), (unpackWindows 8 3 5 0x2c7658da3b880b1b14f1b140028000), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786519672800) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 756631730) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763898071621) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 5240701217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0ff3cb0cd33c8c3ec3c7f3103c733100c03313cc40cd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 5880701217
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f30fb03333c80cdc337cf203c4f31fcc433100c0c30ccc70f1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 7736701337
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0334cf230f833100c000c30300f1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 7736701377
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c803e30f80f100c0c0c0cc40cd
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 7736701397
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8c3e003c0f100c0c0c0cc40cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 7736701537
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc40cd3cf00fc00c03f030f0331
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe3fc8c3e3cf8ffe
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 7736701557
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf230f80f100c0c3c0cc40cd
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 7736701577
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20fc40cd0f3433100c0c3c3cf00f1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 7736701597
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf30f8f3ef03c0f10334c3c00c03300cc4cf2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 9080701217
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc400f1f0fc3cff0000c7cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3c3343c0d0cc343f0d00034300d3f3c4f3f13ffc40c0d
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbff3efc0f83c3eff0f830f20f3c830323cf34ffcd0f0c8303e
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3cff033c03cfc0f3c00cfc03ff3fbf3feffff8f303
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 9720701217
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d00cc400f1000340c0d
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0f0c830f20f3c8ffcd3c334fccd3cf343032
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cfc0f3cc3cff333c0ccfc333ccccf00f
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 10296701217
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f33c8c3e03c40300cc40cd
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 11640701217
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0334cf200c033103c4c3e
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 11960701217
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0334cf200c033103c4c3e
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 12280701217
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00f03c40cd00c0c300cc4cf2
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 12600701217
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83cd33c8ff203c43f100c00f00cc40cd
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f33f8ffe00cfc0f
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 14200701217
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf0ff3c3c0f0f3cc3ff30fc3c3fc30f0cc3f030000c3c030f30c3f330
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330d0fc34fff13f3c4f3f1030340331003c7fff0fcfc3cff0000c4f0f1
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3efccfbf03e0f3c8303e0f0f830320f0c8f3cd3c334fccd3ff3430f2
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfcff3f3fc0cf03f3f0fcf0033f00ff3fefc3fbfcfeffff8f303
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 14264701217
noncomputable def c158tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd815000188620540007b10281000006c0a0400043102819d6c0001434a740000281ed500000a04b5d8000180000000006027578000180ed7600006000000003281
noncomputable def c158tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275b621884ded6d8862137b5b000d84d2d6c003613675b000d84d2d6d8862134b5b0fd89c19d6c3f6270675b62189c1b4ea000fcf4b5b62189c1ed6d8862707b5b0fd89c1
noncomputable def c158tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16615445) c158tlll c158tllr
noncomputable def c158tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b5efb10c55000a01fb154b5efb10c55000bec43156b69fb10c559d7bec43154b5ec310c559d7b0c43154002c310c559d6c3f62137b5b0fd884dada70c43157b5ec310c55
noncomputable def c158tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16bec43b66d3afb10ed9016b0c43b66d3ac310ed9af6b0c43b6405a81b0ed9b4ea06c3b67b5e807ec552d7a01fb15675e807ec55b4ea002bb66bda81b0ed9
noncomputable def c158tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2983257959509) c158tlrl c158tlrr
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780358486093) c158tll c158tlr
noncomputable def c158trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5b00039f99d6c000e7e6d3a8fd8875af6b88621d405a8fd8875af6a3f621d6bda8003f6d016b88621d675b007e9e19d6d0c4278675b7b109e1016a000fdb6d3ae218875
noncomputable def c158trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb5ee218ac29d7b8862b08002e218ac29d7a0036b0bb5e800dac2ada78862b0a75e8000aaa000a0036b08002800068e3a0a0000e0aa828000382ada60001a38b5e800dac2
noncomputable def c158trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4078876768761) c158trll c158trlr
noncomputable def c158trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3a800078f016a00036dd0538000403ada601fab8ab698003afaaf6a000100fb5e8fd8ac2ada70c42b88b5e8fd8ac2000a3f62b0ab698fd8ac29d7a3f62b0ab69fb10ae2
noncomputable def c158trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaf6a01fad8ed3a8003b7baf6bec42d8c05a807eb63b4ea01fad8ebdac310b63016bec42d8c05ac310b63b4eb8862d0ed3a8fd8b43b4eb0c42d8ed3afb10b63
noncomputable def c158trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013590650295) c158trrl c158trrr
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079919139522) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3013719690969) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfc3f6310c7b10862000340018000), (unpackWindows 17 3 5 0x76bd9d7a5af7b5b4eb62d6d5ed6d3a80b5ada7daa0a7420a7aa0a74140028000), c158t⟩
theorem c158tlll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlll.values = true := by
  decide +kernel
theorem c158tllr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tllr.values = true := by
  decide +kernel
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16615445) c158tlll c158tllr (by decide +kernel) c158tlll_closed c158tllr_closed
theorem c158tlrl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlrl.values = true := by
  decide +kernel
theorem c158tlrr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlrr.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2983257959509) c158tlrl c158tlrr (by decide +kernel) c158tlrl_closed c158tlrr_closed
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780358486093) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trll.values = true := by
  decide +kernel
theorem c158trlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trlr.values = true := by
  decide +kernel
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4078876768761) c158trll c158trlr (by decide +kernel) c158trll_closed c158trlr_closed
theorem c158trrl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trrl.values = true := by
  decide +kernel
theorem c158trrr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trrr.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013590650295) c158trrl c158trrr (by decide +kernel) c158trrl_closed c158trrr_closed
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079919139522) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3013719690969) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c159M : Machine 4 := unpackMachine4 14328701217
noncomputable def c159tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c41455ae68003c2500018828a040000007515000105414540000003281000003a8a04ada800018000000000601cd48000180736a00006000002a0a281
noncomputable def c159tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xadb826a835736e09aa0d4ad7026a835735c09aa0d6ed7026a8352b6ea82a0d5cdbaa0a8352b5ca82a0d5cd72a0a835bb5ca82a0d6edbaa0a835
noncomputable def c159tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715171893) c159tlll c159tllr
noncomputable def c159tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae6cd50bb96ddb3542ee5ae6c150bb96ddb0542ee4056cd50bb9bb5c01e20d5b768007bb9000a01e20d4ad70078835735c01e20d4056c150bb9
noncomputable def c159tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56cd5055d6b9b3541574056c15055d6b9b0541575b76c15055d6dda004eee40568003c556b9a3c42ee5b768f10bb96b9a004eee5ae68003c55
noncomputable def c159tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23235464121) c159tlrl c159tlrr
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220020045877) c159tll c159tlr
noncomputable def c159trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b5d3541aa9cd74d506aa2b5d0541aa9cd741506aa000b3541aaaedb800099e000a001daa8002800038e6b9a004d575b76801355dbb5c0000e38002c1506aa
noncomputable def c159trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xadb826a6c2736e09a9b0aedbaa0a6c2735c09a9b0aed7026a6c2bb5ca829b08adbaa0a6c22b5c004daa9cd700136aa735ca829b09cdbaa0a6c2
noncomputable def c159trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686884522) c159trll c159trlr
noncomputable def c159trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x568000a9f6b9b0541caeedb80009ce2b5c000db89ae6800048f735c000273aed700009ce2b6e01e1b09cdb80786c2bb6e01e1b09cdb80009ce
noncomputable def c159trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ae68000acf6dda000dd8c056826a7436b9a09a9d0c05680787436dda004dcac056aa0a7436b9b3541cadb76cd5072b6b9a004dcadae6aa0a743
noncomputable def c159trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887303960363) c159trrl c159trrr
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220020045506) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887316542813) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3c00131e2135420a8026a5414001c0018000), (unpackWindows 11 3 5 0x176ddcdb95b7bb5ce6b8ad736ed6b9a02b40028000), c159t⟩
theorem c159tlll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlll.values = true := by
  decide +kernel
theorem c159tllr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tllr.values = true := by
  decide +kernel
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715171893) c159tlll c159tllr (by decide +kernel) c159tlll_closed c159tllr_closed
theorem c159tlrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrl.values = true := by
  decide +kernel
theorem c159tlrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlrr.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23235464121) c159tlrl c159tlrr (by decide +kernel) c159tlrl_closed c159tlrr_closed
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220020045877) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trll_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trll.values = true := by
  decide +kernel
theorem c159trlr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trlr.values = true := by
  decide +kernel
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686884522) c159trll c159trlr (by decide +kernel) c159trll_closed c159trlr_closed
theorem c159trrl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrl.values = true := by
  decide +kernel
theorem c159trrr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trrr.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887303960363) c159trrl c159trrr (by decide +kernel) c159trrl_closed c159trrr_closed
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220020045506) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887316542813) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 14392701217
noncomputable def c160tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b568003b25755a000ec94000415051500016828a04000000751500003b414540000003281000003a8a05ce4800018000000000602ad480001802b6600006000002a0a281
noncomputable def c160tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x73ab682a0d400280768352b6b682a0d6adada0a8356bab682a0d5aeaaa0a83573aaa82a0d4adaaa0a835739c000ec94002aa0a835ab6aa82a0d4002da0a835
noncomputable def c160tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848715000613) c160tlll c160tllr
noncomputable def c160tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15b682aae5b56da0aab9ab5ca82aae5ae72a0aab9739ca82aae5b56aa0aab9755aa82aae5cea8076835ab6a01da0d5aea8076835015aa82aae4ad72a0aab9
noncomputable def c160tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d5b0541555d56c150555739c01daae40568003b4d015b0541554ad70076ab9ab5c01daae5ae75a0aab92b5d682aae6ad75a0aab9739d682aae5ae70076ab9
noncomputable def c160tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016178907833) c160tlrl c160tlrr
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745848399925) c160tll c160tlr
noncomputable def c160trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280076aa000b0541aa9ce70ed0555ab5c3b41555ae70ed0555000a0000e39b568ed0555755a3b41555ce74150555ab5d0541555ae74150555015a3b41554ad70ed0555
noncomputable def c160trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x755a000123dae7000048f73aa3b41aa9aea80036da73aa000db68ada8ed06aaab6a3b41aa9ceac1506aaab6b0541aa9aeac1506aa000a3b41aa9aea8ed06aa
noncomputable def c160trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745916401322) c160trll c160trlr
noncomputable def c160trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9ca829d0dce72a0a743015aa829d0db56aa0a743755aa829d0cad70ed072bab5c3b41caead7415072b015a000267cad7415072b739d0541cadce70ed072b
noncomputable def c160trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab5c000dd6dce7000375b6b9c01d9d0dce700767432b5c000dd6c05680767436d5a01d9d0dae75a0a7436d5b6829d0dd56da0a743739d6829d0dd568076743
noncomputable def c160trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314081603) c160trrl c160trrr
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986153940111) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744976876885) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b420a85a0a5414001c0018000), (unpackWindows 13 3 5 0x39d56bab56d4adab9ce6b9d56b8ad73aad6d5a02b40028000), c160t⟩
theorem c160tlll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlll.values = true := by
  decide +kernel
theorem c160tllr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tllr.values = true := by
  decide +kernel
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848715000613) c160tlll c160tllr (by decide +kernel) c160tlll_closed c160tllr_closed
theorem c160tlrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrl.values = true := by
  decide +kernel
theorem c160tlrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlrr.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016178907833) c160tlrl c160tlrr (by decide +kernel) c160tlrl_closed c160tlrr_closed
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745848399925) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trll.values = true := by
  decide +kernel
theorem c160trlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trlr.values = true := by
  decide +kernel
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745916401322) c160trll c160trlr (by decide +kernel) c160trll_closed c160trlr_closed
theorem c160trrl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrl.values = true := by
  decide +kernel
theorem c160trrr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trrr.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314081603) c160trrl c160trrr (by decide +kernel) c160trrl_closed c160trrr_closed
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986153940111) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744976876885) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 14584701217
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc343c0d0cc34300d00cc400f1000340c0d
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0f0c830f20f3c8ffcd3c334fccd3cf343032
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcfc3f3ccfcff033c00cfc033cc0cf03f
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 14648701217
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d003340c0d000c40331003c4330d
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c162tll c162tlr
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfcff033f00cf3033c0fc3c3e0f3c8303e0f0c8f3cd3ff3430320c3c8f003
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 14712701217
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c0f3f0fc3c3ff303c3c0fcf0fccc3fc303ccc3f030000c0f0303f0c0ff30
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc334f0cd0fc34330d03c3400cd030340331003c400313ffc3fff0030c4030d
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f8f0030f3c83f320c3c8303e0f0c8ffcd0c0c8f3cd3f33433cd0ff343332
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfc3c3f3f0fcf33f0c0fcf3c33ff0cf0c33cc0cff033f30cf03f
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14840701217
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3343f0d003340c0d000c40331003c4330d
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c164tll c164tlr
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfcff333f0ccf3333c0fc3c3e0f3c8303e0f0c8f3cd3ff3430320c3c8f033
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 14904701217
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d7800742d2b5e8a410b40000ed04150000001d05400022904152b5e001d0b400000e828100014820a056d9800018000000000600ad980001800000000ca040005a08281
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb6d208a3d015b68228f5eb680e8a3d6bd601da0d405680e8a3d015b48228f4002c1148356bd704520d40029d148352b5e3b410b56d78ed042d6bd674520d40028076835
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569712571437) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af5800038e000a001da896d780035d95b5f6821744ad780035d9000a0000e38ad7d2085d15b5f4821744ad780e85d1015a000ed35eb68003b4d5b5e03a1744ad7da085d1
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a01d9f0deb680767c37ada7451f0c056c1147c37adb0451f0c056800099f7ada000267c0028ed06a2000a8a41a89af5a2906a26bd63b41a880569d147c3
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852607329954) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110668180029) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1da08a1d141da08a42d04520801d0001c0018000), (unpackWindows 7 3 5 0xb6bcad7bd6d015ad7ac0028000), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569712571437) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852607329954) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110668180029) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 14968701217
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b414540005a0a2810000001d45400042905150000000ca0400000ea28100000000601ed480001802b660000600000520a281
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15b0a428f400280768352b5e01da0d5ed78076835000b68520d4ad7da14835000b48520d4ad7d2148357b5f48520d5ed7da14835
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852875750181) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b5e3b41b480028ed06aa2b5f0a41b49ed7c2906d2000a0000e3800280076aa015a3b428f5af68ed0a3d015a000ed34002c2906aa
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6bda01d9f0c056da147c36bdb6851f0c05680767c3015a000267c056d2147c32b5e000db69ed780036da6bda000123daf6d2147c3
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119447676626) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852945533501) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed685290a0ed08520001c0018000), (unpackWindows 6 3 5 0x1ed795af6bda02b40028000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852875750181) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119447676626) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852945533501) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15032701217
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef78003b25000b4a520d40000ed05150000001d45400052905156bde000ec9400000ea28100014828a04ad9800018000000000601ef480001800000000ca040005a0a281
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1af78ed4a3d7bde3b528f40568ed4a3d6bdf6a528f5ef7da94a3d2b5e3b528f5ef7d294a3d015b6a528f4ad7d294a3d000a01da0d4056d294a3d6bdf4a528f4ad7da94a3d
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766068789) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x56da947c3015a01d9f0c056800099f6bde000123def7800048f015b4a51f0c00280076aa000b4a41aa80568003b4d6bde01da8f5ef78076a3d000a0000e380028ed06aa
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b5e000df6def780037db7bde3b51f4daf780767d37bde01d9f4def7da947d32b5e3b51f4cad7da947d36bdf4a51f4def7d2947d36bdf6a51f4daf78ed47d3
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745129199571) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745043094077) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x761da96a5294a0ed0a520001c0018000), (unpackWindows 6 3 5 0x1ef7b5ef2b5e02b40028000), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766068789) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745129199571) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745043094077) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 15224701217
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c7fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd3f33400cd0c334f0cd0cc340f0d003c40c0d00c343f0d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0f83f320c3c83cf20c0c83c323cf343fcd3ff343332
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcfff33c0fcfc3f3c3ccfcf33f0ccf3333fcccf3f3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15480701217
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b0a04000328c2812c64ca31fa0b1b80002810000000ca04b192d6b7b02c64c5adec0b19000b7b000000000600a7400001802c6405adec0b19518b7b0
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162b5bf324058b16fcc9000ac5b2914002d19aa45016205bf326372816ca1db94e000f284b1bad946150000002d8540002d946150000cd51854002ad6ca45
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111723137) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xab6522c8002b3548b2000a0001638a7c800058e000a002e2c8058b16b6650163462d994058816b6650162ca33576e53800b6650162b5ad9963728000382
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58b16c9530163466a54c0588000baf016205b254c058ad6c9532c73462d6f8b1cb28c5be2c7205ad6f8b1cad6b5be2c72c5ad6fae538000403
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564701118) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23842061513) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x519a66a8b651946316c5ad805b28c5b16b5ad605ac0058000), (unpackWindows 6 3 5 0xb1b80b1b94f1b940028000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111723137) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564701118) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23842061513) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 16120701217
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c6e0000a04b19b1ef7e02c66f7bdf80b19e28c7e82c6601bdf80b19d18f7e000000000600a7480001802c66000df80b198def7e0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa37e291400033546158dca01e2876e538003c250000002d854b1b8f14615000005b0a04000628c2810001aa30a040003f14615
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001638058bdefc4d01638a3357637280003820163463f1340588defc4d000af7e2914002d19aa45016201bf134058b1efc4d
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x163466a74c0588df89d30162c7e274c058bdf89d3b94e000120c0588000baf000a3c522c8002bf148b2000acd522c805880789d3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135922) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723487301) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x519a7bf0c7e06fc007866a8fc5078a3def63de37be8c7806fc518002c0018000), (unpackWindows 6 3 5 0xb1b80b1b94f1b940028000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135922) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723487301) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 16760701217
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca30a040006a8c2812c64b651fa00000003281000005b0a04b192d6b7b02c6545adec0b19000b7b000000000602e7400001802c6405adec0b19328b7b0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58d16fcc90162ca3f324002b29aa45016205bf324058ad6fcc98dce000f284002ad6ca450000b65185400053546152c6e05b2874002d16ca45
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46613) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad948b2000b4d522c8002800058eb9f20001638002800b8b2016345ad994058b28b6658dce002d994058816b6650162b5ad994b1b8000382
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58d16c9530162ca6a54c0588000baf016205b254c058ad6c9532c72ca2d6f8b1cad945be2c7205ad6f8b1cad6b5be2c7345ad6fa3738000403
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564701118) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23804333405) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x65354d516ca516c5ad805b1945d16b5ad605ac0058000), (unpackWindows 5 3 5 0x163701631b9c0028000), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46613) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564701118) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23804333405) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 17400701217
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c66fc51fa0b19d1ef7e02c678a3df80b198f147e82c6601bdf80b198def7e000000000602e7480001802c66000df80b19bdef7e0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf7e2914b1b8078a1d8dce000f0940028df8a450000002d8540003f14615000005b0a04000628c2810001aa30a040005354615
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa002e2c80588f14d5d2c6e0000e08002800058e0162f7bf134058d1efc4d000b8a6a914058806fc4d016237bf134058e28fc4d
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58e29a9d3016237e274c058bdf89d3016347e274c0588000baf000afc522c8002d3548b28dce000120c05880789d3
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686901426) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757041733) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc53547e1efc0df800f14d51f8a0f14c51f47bdef78def00de002c0018000), (unpackWindows 5 3 5 0x163701631b9c0028000), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686901426) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757041733) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 18040701217
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000012a2812be004a9b80af8252a6e02be0a4a9b80af825296a82be0a4a5aa0af800096a800000000601f5300001802be004a5aa0af825496a8
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15ea4b6f04057a54dbc1000a95624f4057812dbc1015e94b6f04afa8003b99000a94aa4f4000255251500018928a0400000095150000ac49454002a92a93d
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44343937) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2bee00252d8afb81294b6000a0025ea8002a5527aa000aac49ea8057a54955d000a0001238057a52955d2bea0025574057812955d015ea4a5575f5b800048e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57a92a84b015e956212c0578000aa7015e04aa12c057a52a84b2bee94a92d8afba92a4b62beea4a52d8afba5494b62bee04a92d8afa8000303
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754745250998) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489326165) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4ab0ac492a9292a4a5404a92a4a9294a5204a40048000), (unpackWindows 4 3 5 0x2bea02bc0028000), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44343937) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754745250998) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489326165) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 18680701217
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5b693d00016c49454afa8003b1d000000254540005a4a28100018928a0400036d25150000000ca04af88ecd6d82be201d9b80af8b5ad6d800000000601f5380001802be366b5b60000012a281
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15f66da32c0578ed88cb015e0002a9c002db127aa2bea0000e0c057b5b68cb000a0025ea80578076c55000a0001238057d9adb45000a3b624f4057b5adb45015e3b36d14002b6d27aa
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765159741) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db166d9adb0076b624db48766d9ad6b5a00240018000), (unpackWindows 4 3 5 0x2bea02bc0028000), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765159741) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 20536701237
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf230fb0cdc3c40cd33cbf31ccc4f31f330030c030ccc0cc40f1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 20536701297
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10334ccc00c0cf03fc0fcc
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3fc8c3ec0ff0ff
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 20536701337
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfccf230f8f3e0cc40f100c030c33300cd
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 20536701377
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcc3e0cf8f3e03c40cd00c0ccc0cc4cf2
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 20536701397
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f103343cd3f3033100c00f033300f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcffe30f8f3e33fbc3f
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 20536701497
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf230f80f100c0cfc0cc40cd
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 20536701537
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc40f10fc43fc00c03f033f0ffc
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe33c8ff230f8ffe
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20536701557
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3e33c8ff2f0fc0f10334ffc00c0cfc0cc43cd
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 20536701577
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343f1033433100c0cfc3ff00f1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe3fc8c3e33f8ffe
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 20536701597
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f10334ffc00c03f033f0331
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcffe3fc8c3e33fbc3f
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 23096701217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fc3cd33c80f100c03310334ff2
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 24760701217
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf23fc80f100c03300cc40cd
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 25400701217
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203343cd33c80f100c03f00cc43f1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffe0fcccff
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 825021397
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd3334cf13fc430d00c433100c00cc0f300f1
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0cccf3efcfbcfe3fc8c3e30c8f3233cbc3e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1337501277
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c803e30f80f100c00cc0cc40cd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1337501297
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c8c3e003c0f100c00cc0cc40cd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 5241501217
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0334cf200c033103c4c3e
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 5881501217
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f03c40cd00c0c300cc4cf2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 14137501297
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f33033100c0c303333331
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3ec334cf2f3cb03f
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 18041501217
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad68a040006b5a2810000000ca05b59252a7e86d64a4a9fa0000012a2816d649525ea1b5925297a86d64a4a5ea1b5900097a800000000602b7300001806d6404a5ea1b59012a7e8
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b5b8009565036a04a5594006a55ad55001a94ab554006a92ad55036a04ab5740daa52fcc9036aa4bf3240002b5ad356d6e000f264000255ad35036a04bf3240daa54fcc9
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38165) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b5ca52a4be6d72a4a92f9b5ca5494be6d7294a52f9b5ca9294be6d7204a92f800280098aa6d7200252f8002800048e036aa4a55940daa549565adf20001239b5c81294be
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdaa92a96b036a956a5ac0da812a96b001a956ab1c006ab5aac7036a94aa5ac0006b51697036a0002e9c0000131697000aad6a3a9b5b80003030000ad45a5c0068009ac7
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 710256874) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58692113765) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xad692ad292a4a5404a92a4a9294a5204a40048000), (unpackWindows 4 3 5 0x6d6e06d40068000), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38165) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 710256874) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58692113765) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 18681501217
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b59bdf87e86d6787e1fa1b5980787e86d663c3df81b59bf0f7e06d6637e1fa1b598def7e06d66f7bdf81b5980037e000000000602b7380001806d6601bdf81b59e1ef7e0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36b87bf1340da8f0fc4d036a01bf1340da8defc4d036af7bf135b5b8003c1d0000fc6b4d40006b5a281000004a8a04000635a28100000025454000635ad35
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6d6e0000e0c0000131697000a3c6a3a8002bf1a8ea000b8d6a3a80da8078d5d000a0001238006e1f8d55001a37e3554006bdf8d55001a3c6b55400280098aa
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36a3c6a7ac0dabf1a9eb036a37e27ac0dabdf89eb036b87e27ac006bf1aac7001b8d6ab1c0068009ac70001ad45a5c0da8000ba7001a3c6ab1c0da80789eb
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104142487) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58719272013) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xc6b4fc6878d61f87bf037e003c3f0f1e1f87bdef78def00de00240018000), (unpackWindows 4 3 5 0x6d6e06d40068000), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104142487) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58719272013) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 119109257
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00c0c33c08302cc08c3ec3370f1033403100c000c03c4c02
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 119109277
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c08c3e000c0cd00c000c03c4002
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 119109297
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3e000c0cd00c000c03c4302
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 119109357
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030cf020c0b30230fb0cdc3c40cdc0c4030003003103c4c02
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 119109457
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003030ff02cc08f0230fbc0203370cd03c403000f0c31c3c4302
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 119109477
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c330fb3023c0b00330080cdc3340f100c003cc3c4302
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 119109497
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333430cdcc3373cf1033c43cf10033430f130cf000f1300f00030300c0003c00cf330f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3cc00c00c3cc30cf33e30cf8333e3c0fb3ccd00c08303e00cf83003
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 183109217
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd000b0f100c003103c400d
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003030cc3e0c0b3023c08003
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 247109217
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc300f8c3e033403003c4302
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1591109217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80c3033403003c4302
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14391109217
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e030c0cd00c0c3003c4302
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1783109217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334f3100c0331ccc7f31
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80c3c30ccc2cc08f02fc0bcc2
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14583109217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdccc4f3100c0c300cc7f31
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80c3c30ccc2cc08f02fc0bcc2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c209M : Machine 4 := unpackMachine4 759109257
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230fb0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 759109277
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c3ec3370f10334c0c00c0c3003c7002
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 759109297
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033c3370f10334c0c00c0c3003c4302
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 759109457
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 759109477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0203370cd03c403030c0c3cc3c4302
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 759109497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfc33400cd3c3340ccd003c4333cfccf0303c000c3f030fc0f00cf1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3fc3cc00f33c3cc0cf33c0ccf33efccf8033e00c08303e0ccfbf033
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 823109217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e30f80cd00c00f13034302
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 887109217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f3033403003c4302
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2231109217
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff340ccd0cf3400cd0cfc43ff10c33430f133fc000f1333c00030300c0c0f030fc00cf1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0c03c330f003ccf3fe3fff80cf33c3f80f3e0fcf8033e0c0f8f03e0ccf8fcfe
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 15031109217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333433cd033c400cd0c334f3f03ffc0f0f0000c0f0303f3c000f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc00f3033cc303f0ccf80f3e00c08303e00cf83f3e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1591909217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c0302000c000f100334303e
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14391909217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c03030003c4303e
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 2231909217
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xde2ac302026715b36b675000000016c302026715b36fed900009dad9bc4d0267100003ed9026710000b6750000066f156150000066f1b281000000000b6154ce36dad9b7e000000000001804ce36000001804ce3602d9b7e000000000032810000902d9bc4d
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x26715b378b57001330000b8b30013366f158b300009de2ac99b00000c5586483000090016c99b0267100000b2f000055b378aee001330016cdc60013366d6cdc64ce3d02d9b5be4ce3d0000058e000005b378da64ce3ddad9b5be0000002d86483
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837902) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xdad9b02d9b5b37866f15de2ac66d6c0016c5b36b0000b00000), (unpackWindows 4 4 5 0x133026710000900000), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 3) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 3) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 3) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837902) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 15031909217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1338f36fe5d000005b0c08004bf9bc4d0001bc558540048f9bc4d4ce2000f97400000032810001bc6ca0671b8f9b7e00000000060271b80001809c6efe6df80000000b615
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99ef158b34ce3cde2f5d3388000baf001205b266c004e2ac99b0266002e2cc002f378aee0000b61920c099807cdc6000a00016380007378da60267b7f37180005586483
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103465730) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdbf801f1fcd8f9be6f1bc579b7e2ac02d8002c0018000), (unpackWindows 4 3 5 0x26699c40048000), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103465730) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 120709257
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf1fc3c700f13c3c40cf1c00c4c30cf0c30c00c000c3c030f003000f1
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccd333340ccdc3337cccd3c33400cdc0334fcf10f3c73cf1ff3c7f0cd
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfb033e0c0f8f332fcccbf03e0ccc8c332f0cc80332ff3343032c0ccb3332
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30ffcc30f30cf0c3fc30f3cc30c30ff33e3c00f333ef0cf8333e3ccfb30c3
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 120709297
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc330f8f32fcc80030cc80cdc3340f100c300cc3c7332
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 120709357
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f031f0c3030313c0c7c00c000c3c03030030c30c
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd033c400cd3c334f0f13f0c7fc31003c7f0f1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00cc8f332fccc8f0320f334fccdff337f032
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30c30ff0c30f30ff33e00cf8333e3ccfbf003
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 120709457
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c40cf1003c730f13c3c4c33cf0cf0c03c000c3c030f00f33031
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33343ccdfc3340ccd3333430cdcc337fcf1cf3c4fcf100334f0cd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8033efccc8303e3c0f83332cccc8f0323f337fccd00cc8f332
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30ffcc33c30ff0c30f30ff33efc00f333ef0cf8333e3ccf830c3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 120709497
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3340ccd003343cf1cf3c430cdcc3c400f10c3c4c03c000c0c03030cf00cf1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c33ccfb3003cc30c033e30cf8303ecf33403323c0f8333e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 184709217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3370f100c303103c700d
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330ff320ccb3323cc8c3e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 248709217
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8cc3ccfbc3e0cf8f3ec0f8ccd0cc8cf100c00f10334c3e
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1592709217
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03cc3e3ccbf32330f0cd0ccb0f100c00f10337332
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 14392709217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f30f8f32fcc8cc30cc80cdc3340f100c0c30c3c7332
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 440709257
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc8c3e03c40300c300cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 440709357
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd0c30f0c00c000c3030031
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33cf8c030cc8f3230fbc03
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 440709457
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e330c33e30fbc3e3cf80cd33340f100c033c33c4332
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 760709257
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7c031003c7c0f1fc030f30c000c3f0303c033f30c
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdfc3340ccdf3337c0cd3f3c7fcf100334f0cd
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33efccc8303ecc0f803323f337fccdcc0c8f332
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30c3cff0f30f3cff33e0ccfb333e3ccf8f033
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 760709297
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc8c3ec3370f10337c0c00c0c3003c4332
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 760709457
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd0333400cd033c7fcf13c337f031003c4f03c000c3f0303ccf3f0f1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30f3cff33e0ccf8f33efc0cc303efc0fbf0323f337fccd00cc8033e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 760709497
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd0f334f0cd033c400cdfc334f33cfccf0f03c000c3f030fc0f000f1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cffcf3fc0cc30f3fc3cc333e3ccf8303eff334033200cfbf33e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 824709217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3ef03403003c40cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 888709217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cfc3e0cf8f3e333433200c00f10334c3e
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2232709217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334f3cd00334f3f13ffc4f0cd003c7c3f0f3fc3c0f0000c3c030f33c0f0f1
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f0f3cffffe0c3ccf00fff3f83f3efc3fbf03e00cc8303e0ccfbf3fe
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 15032709217
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400f100334f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc3cf33c0fcf33f0ccf83f3e3ff3403320c0f830f3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 121509257
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcc300cc8303e003c4003000c3000cd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 121509297
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c303e0000c00c3003c400cd000c0000c00c300332
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 121509437
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c30cc80cd0f34c3e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 121509457
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3343cf10033430f1000c0033c003c40cf1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c333e3ccf8f03e0f33403320c0f8033e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 121509497
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd0c33730cdcf3c40cf10f3c400cd0c3c4c33c003c4c03c000c0c03000cf330f1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc3cc30f30030c30c0cc30ccf8033e30cf8303ecf33403323c0f8f33e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1593509217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003ccfe30f8f3e3ff83cd0fc40cd0fc00300cc00f003c4332
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14393509217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3cf833230f80c30334ff003c4f3000c0c3033c03cd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 761509237
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10334f0c03c4cf1c3c33f000c3030ccc0c0c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cff3ef3fbffef0f833e3f3433230f8f3e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 761509277
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323337cf10337ccd03c7f0cf333c0c00c0c0c3c30cf1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf8c3ec3cb03ef0f8f3e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 761509437
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf83323334fcd30f80f130f0f3cf3c0030f0c3f30ffc00cd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 761509457
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30ccfbf33e0c0f8fccd00ccbf03e3c334fcf10033400f1000c0333c3c3c40ccd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 761509497
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd3f337f0cd00334f0cd03337f33c003c7f03c000c3f0300ccf00cf1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf33c3cff0f3033ccf33efccf8033e00cc8303e0ccfbf033
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 2233509217
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34cf13fc40cdc3c33f000c3030ccc00f1
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fffe03ccc0f3cfbf3e30fbc3e0cfbcfe
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 15033509217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc33e0cc8c3e3cf8ccd03c40cdf3c0030f0c3f30ffc0fcd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 182477217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3e0c0c03003c40cd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 246637297
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030308c3e000c0cd00c000c03c4002
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 246637437
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c230f80f100c0c3000f00cd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 246637497
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300f0c230f8303c0080cdc3340f100c003cc3c40c2
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 246797217
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200340cdc3340f100c0031c0c70f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003030b0c230fb003
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1527117217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f8303033403003c40c2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 14327117217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e0c0c0cd00c0c3003c40c2
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 248237277
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330f80f2c3c8303c3370f10334c0c00c0c3003c7032
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 248237297
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330f80f2c3cb003c3370f10334c0c00c0c3003c4032
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 248237497
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c3e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 7928397217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e0c0c0cd00c00f130340f2
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 20728397217
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3c340cd33343f100c00f003c4c0d
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ff830300fcf3e03c83f230f8cfe
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 248557217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8303033403003c40f2
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1590477217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c3033403003c4c3e
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 2870637217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0c0cc3ef0f80c33334cf1033403100c303003c4c02
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2872237217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f8303030c0cd333403100c3c3003c4c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 4150637217
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c00200c00f10334c3e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 4152237217
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f8303030c0cd00c0c3003c4032
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9270637217
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33433cd0ffc430f10cfc400cd030c4cff0000c4c0f0000c0c03030fc000f1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00c33fff803030003cf03e3c3f83f020c00833020c0f8f3fe
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 9272237217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c400cd3cfc0fff0000c0f0303c3c00031
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c00c30003c030f0fcc8303e0ff3430320ccc80303
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14390477217
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c0c3003c4c3e
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15670637217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c303030c4cf1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c330fbc3e0c0c03f
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 15672237217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3c3030c4cf1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c330fbc3e0c0c03f
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1782637217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd0fc40f133c4ff1cfc30f00fc333000c303003c0031
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cffe33fbcfefffbc3e3cf8f023f34c0230fbf3e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 3062637217
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34ff133c43f103373f000c733000c3030c3c00f1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30ff3f8ffefff8f3efcf8c3e3008f02f0f8cfe
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8182637217
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 9462637217
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 10742637217
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd03c4cf13fc70f0cfc033000c3030ccc0031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3ff3ef3fbffe30fbc3e0008c023c08f3e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 12022637217
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fcfefff8003f0f8f3e3008f0230fbf3e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 14582637217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40cd00c40f133c4cf0cfc333000c3030c3c0ff0
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33ffcfbcfefff8c3ef0f8c020f34fcd3c08f3e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 15862637217
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 18422637217
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f3430d33c4ff103373f000c733000c3030c3c00f1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c33f000c303330ff3ef3fbc3e3c08c3e3cfbffe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 20982637217
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33343f103c4cf13fc70f0cfc333000c303003c0031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcffe33fbcfefffbc3e3cf8f023f34c0230fbf3e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22262637217
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 502797217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300200334c0cd03034000d30034cc0d003c4cc3130cc4c031000c00031030c4c0f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00f3c3e0000f3003cc0fb30c20c0f833020f00b3c02ccc083c3e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 502957217
noncomputable def c292tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1690541ec4000415051500013541454000414628100000000600000000328100009518a040000009515
noncomputable def c292tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16905414f68ca00137b1a3e8004dec68fa4d507b1a3e90541ec405a4d507b1a3293541ec405a00137b1
noncomputable def c292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803071518641) c292tlll c292tllr
noncomputable def c292tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123a8ca001353da3e8004d4f68fa4d5053da3e905414f405a4d5053da32935414f405a001353d
noncomputable def c292tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa32935418aa8fa415062a016935418a805a415062a000aa82a868b4600009a6016800258aa8ca415062a
noncomputable def c292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672311834) c292tlrl c292tlrr
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803071518013) c292tll c292tlr
noncomputable def c292trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1ea82a908b47aa0aa42651ea82a9099462a0aa42a328004d8aa8fa001362a2d18a82a909f462a0aa42
noncomputable def c292trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1e000273994600009ce7d180002739947826aa42651809aa909f46026aa422d1e09aa909f47826aa42
noncomputable def c292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774707259970) c292trll c292trlr
noncomputable def c292trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1ea82a14d9462a0a8537d18a82a14c002aa0a8537d1e0002738000012a3030000a828c0cb462a0a853
noncomputable def c292trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09aa14cb47826a853651e09aa14d946026a8537d1ea82a14c002826a8532d1809aa14df46026a853
noncomputable def c292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737224136787) c292trrl c292trrr
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737180056014) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815969003050) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2735420a8026a541404a80048000), (unpackWindows 11 3 5 0x147d28ca00b47d1eca3cb47be8c65185a300028000), c292t⟩
theorem c292tlll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlll.values = true := by
  decide +kernel
theorem c292tllr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tllr.values = true := by
  decide +kernel
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803071518641) c292tlll c292tllr (by decide +kernel) c292tlll_closed c292tllr_closed
theorem c292tlrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrl.values = true := by
  decide +kernel
theorem c292tlrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrr.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672311834) c292tlrl c292tlrr (by decide +kernel) c292tlrl_closed c292tlrr_closed
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803071518013) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trll.values = true := by
  decide +kernel
theorem c292trlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trlr.values = true := by
  decide +kernel
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774707259970) c292trll c292trlr (by decide +kernel) c292trll_closed c292trlr_closed
theorem c292trrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrl.values = true := by
  decide +kernel
theorem c292trrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrr.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737224136787) c292trrl c292trrr (by decide +kernel) c292trrl_closed c292trrr_closed
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737180056014) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815969003050) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1783117217
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x95150000000003281000000254628100000a25462810000c525547a82cf560012acd000000000001802cf56000001800000c025547a82cf564a92acd0
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x167a5254957500005551309e90167a000095750167a025495750167a02559ed90167a52559ed9000050255454d000055255454d0167a00003ed900005001309e9
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1252589233) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2cf5d4a92a4e6000b300009d42000b34aa89d422cf5d0012a4e6000055512ad1a0001d025544be000050000048e2cf5d0000048e000050012ad1a0001d525544be
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb34a92aa6b000ba0000982b000ba4aa8982b000b30012aa6b0167a02554b27000005512a303000004aa8a6170167a00000b270167a52554b27
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1221379) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1252562293) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x52554025545512a4a92a0012a4aa8952549025490000900000), (unpackWindows 4 4 5 0x167a000b30000500000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1252589233) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 3) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1221379) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 3) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1252562293) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 8183117217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f1003340c31000c0f030030c03331
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00ff303c03033c308303e0f0f8c0c3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 14583117217
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d78000fd940028fd6655000bbf59954b5e6fdbf2d00000025854b5e0fdbf2d0001eb47cf40002586281af17edfb7600000003281001fbf5a2c00000000180af3200006000078fd68b0af1601fb76000047c6281
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x179eb465ec05a807eb73016bedfadccb5e0fd65c72d78000329c05e00099332d79bf5971c0005a3e303016beb47928000012c303000b68fb868002da32af1000a0001238002812ce1a016a00279280007acc797
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672344817) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf6fd68f803f6fdb1fb7bf587eb7ad1025800240018000), (unpackWindows 4 3 5 0x2d7802d40028000), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672344817) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 20983117217
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313ffc00c310ccc4fcf0000c0f0f0033c0f3f0
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc20cc083f023c30833cd00fc400cd00f343fcd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c303c0cc0c33330c3cfe3ff08303e0c3f80303
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3ff00ffc33f03cffc0ff
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1784237217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10337ff000c40f103c3cf000c3c30fcc03f0
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfe3ff83033cc8c3e0f34fcd30c8f3e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3064237217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f10fc40cdf3c3ff000c3c30fcc0031
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f8ffe0c0cc3e3f34c323cc8f3e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 8184237217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 9464237217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 10744237217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0c0cc323334fcd00c8f32
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 12024237217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c7cf000c3c30fcc3ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0030c0cc3e3f34c323cc8f3e
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14584237217
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c3c30fcc3cf0
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0c0cc3233343cd3f34f32
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15864237217
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1f3c3ff000c3c30fcc0031
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e30c8f3230fbf3e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 18424237217
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f10c340cdf3c3ff000c3c30fcc0031
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0cf3e30c8f3230f8003
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 20984237217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c43f103c3cf000c3c30fcc3ff0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfe3ff83033cc8c3e0f34fcd30c8f3e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 22264237217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1784717217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03f30fc0330f8f3e0c0cc323c340cd03c40300cc00313034f32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 8184717217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0fcc3f00cc3e3cf830330c8f0d03340f100c00313034f32
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 14584717217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c3403100c0c303cc00f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f30fc033cc8c3e3cf8303
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 20984717217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8f0d03343cd03c43f100c00f000c4c0d
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03f30ffc33ffbc0330f8f3e33f8303
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 566797217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300300c0c30c2000f8303e3003400cd000c00331003c40c02
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 2102477217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff103340f100c00f00fc0cf1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe3f34c3ef0fbcfe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3382477217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30fbc3e0ccc0cd00c00f133c4ccd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 4663437217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80cd33340f100c033033c40c2
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 4665037217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c03f003c4ff1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe0fc8c3ef0fbcfe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 5942637217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008c3e33340cdc337ccdf3c70f133c4c3100c303003c4c0d
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f003f00fcc3ff3303cf33300cc3333ccf0f3
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 5944237217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3e33340cdc337ccdf3c70f133c4c3100c3c3003c4c0d
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f003f00fcc3ff3303cf33300cc3333ccf0f3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 8502477217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fc3e3cfbf3e0334ccd00c00f133c4c3e
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 9782637217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8333f0f8f3e3008f0230fbf3e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 9784237217
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1f3c3ff000c3c30fcc0031
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8333f0f8f3e30c8f3230fbf3e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 11062637217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80cd33340f100c033033c4002
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 11063437217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf8ccd0008cf100c00f10334c3e
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 11064237217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf8c3ef0fbf3e3334cf10334f3000c0c3003c4032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11065037217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c00f003c4ff1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14902477217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffffe0ccfc3e3f34c3ef3f8ccd3fc40cd03c403033c0ff033c43cd
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 16182477217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30fbc3e0ccc0cd00c00f133c4ccd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 18742637217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf00bc0d0334ccd03c4cf100c3030f0c7cf1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f0fbc330cccc3f
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18744237217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cd3337ccd03c4cf100c3c30f0c7c0d
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f0fbc330cccc3f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 21302477217
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c00f003c4ff1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 22582477217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffc3e3cfbf3e0334ccd00c00f133c4c3e
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 23863437217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf80cd33340f100c033033c40c2
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 23865037217
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c03f003c4ff1
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 25142477217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03ffcfbc3e3cf83333334f0d0334cf100c00f13034c3e
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 886637237
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc333f308c3ecccc0cdc3340f100c300cc3c4cc2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 886637277
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccfcc230fb33300080cdc3340f100c300cc3c4cc2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 886637337
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccc230f80f100c0c30c0300cd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 886637437
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccfcc230fb333c3370f1033703c00c0c3003c4cc2
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 886637537
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0ccccc203343cd3f0b0fccff0ff000c0cf0c0f00f1
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 886637577
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3333308c3e03c4030c0f00cd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 886797217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd300b0f100c303103c700d
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc33f308c3e30cc333
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 8566957217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cfbc3eccfbf3ec0f8ccd3308cf100c00f10334c3e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 21366957217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c0f8fcd33343cd33083f13fc40f100c00f033c40cd
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33fcff8ffefffb0fe33f8f3ef0fb33efcfbcfe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2167117217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33c03f33330f83333ccf0cd330b0f100c00f10337cc2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 8567117217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3e0ccc0cd00c0c3003c4cc2
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 14967117217
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccf03fccccc3e0cccf3333080cdc3340f100c0c30c3c7cc2
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 21367117217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3333f08c3ec0fc0cd0f34ff000c0cf003c4cc2
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 888237277
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf3330f8cf2f3c8333c3370f10337c0c00c0c3003c7032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c349M : Machine 4 := unpackMachine4 888237337
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330334cf230fbc0c00c000c30300f1
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 888237377
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33333c8c3e03c4030f0300cd
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 888237537
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfe3ff8ff203343cd33c8c3e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 888237577
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0cccc3e33c8ff233f80f10337cfc00c3c3cfff03cd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 8568557217
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fc3e3cfbf3e3334cf200c00f10334c3e
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 21368557217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83cd3f34cf20fc40cd00c00f003c4ccd
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 2230477257
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1e3b0000048e000000252966d000050000048e000f10000966d000070012fde1000000252fde1000070012966d3c6d200000a2500000000032810000000009615000f8000097b0000000000018001e360000018001e360000992400018001297b0000f100003dd9
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3c6cb000008d3000070012cc4701e36000145cb00007000098b3000f100000b27000f100129b2700007025298b3000004a52c3838d97100000383000000012c3835c4e7000003830001b001294be39ce70000038389ce700000383b2e2700000383000000252cc1f
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1078036829374) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x2529001290000900000), (unpackWindows 10 4 5 0x1e368d971000f13c6cbb2e275c4e789ce739ce70000700000), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 3) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 3) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1078036829374) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 2230477277
noncomputable def c356tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xeb18c97f38cf2800972b84b4800978c487b000978c40e68009528000304b166a80000000060026400000600867800006008b2800972b8
noncomputable def c356tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b2abc9bb6087b0009b55c8b298c9bb60cf298c9bb6087324e183504bba4e183500eb30c97f3887304d783504bb84d783504b48009b55c
noncomputable def c356tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1010051940152) c356tllll c356tlllr
noncomputable def c356tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30a014b4b0c9e58487b30c9e58400324e1e3a087b18c9e5844b4abc9e5848b2b0c9bb60cf2b0c9bb604b498c9e58487b2bc9e584
noncomputable def c356tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xcf0c0034e790e4c0094065001c4a946698b0c0034e7900018c9385500018b32a3100030f12a310e4c003324100030c93855
noncomputable def c356tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 594965) c356tllrl c356tllrr
noncomputable def c356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14236403743584) c356tlll c356tllr
noncomputable def c356tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xcf0ebc9b0ed87164e1a8dd4b9e4e1a8dd8b0ebc9b0ed001e4e1d0d587144d7a8dd8b0c0095c9dcf0c0095c9d001e4bf6ab14b9c4d7a8dd
noncomputable def c356tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8b0ebc177314b9c4b96f2987164dd6f294b9e4dd6f290e96bc99d1d0e970c99d1dcf0f0c9b0ed4b4800fbef187b000fbef187144b96f29
noncomputable def c356tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9556047016173) c356tlrll c356tlrlr
noncomputable def c356tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x87b2be5d58d4b498e5d58d87b18e5d58d4b4abe5d58d87b000fbf694b48017d57d8b0f0c17731cf0f0c177314b4800fbf6987b0017d57d
noncomputable def c356tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x87b30d1c7c94b4abd1c7c987b2bd1c7c94b4b0d1c7c94b498d1c7c987b30e5d58d0e96bc18fb90e970c18fb987b18d1c7c9
noncomputable def c356tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5174108476813) c356tlrrl c356tlrrr
noncomputable def c356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14228887009073) c356tlrl c356tlrr
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7594923149) c356tll c356tlr
noncomputable def c356trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x544b192cea57c0002e3ed97c0002e3e0e8c00962a6d8f00001e26a5680001e262664000120e869c000120ea4f00001e26d9680001e26
noncomputable def c356trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xd9c84b1a32686ee4e193064b1e4e19306a5c84b1a3260ed70c9c2fe86ec4d79306cedc009aee60ed58c9c2fe0ed6bc9c2fe4b1c4d79306
noncomputable def c356trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9542344224486) c356trlll c356trllr
noncomputable def c356trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x8add8c9c376d98c4d7cb46a58e4e1cb46d98e4e1cb46a58c4b1cb46d98c4b1cb46d9c84d7a326a5ca4e1a326d9ca4e1a326a58c4d7cb46
noncomputable def c356trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x30e8181f000048a0e03000249c0e0300018aa181fcedf0c9c3768adebc9c376cedebc9c3768adf0c9c37600564e193c6
noncomputable def c356trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14215683883894) c356trlrl c356trlrr
noncomputable def c356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11392481993510) c356trll c356trlr
noncomputable def c356trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b9c4ae950f001f0c94a73001e4ce589787144ae950fcf0c0003c5f001d8c94a73001c009262b001c4a0344f8b0c0003c5f001ebc94a73
noncomputable def c356trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xe94beacf4b0e944b1a5270e944d7a5270e964e1a5278b0f0d499174b9e4d8950f8b0ebd49917cf0ebd49917cf0f0d49917
noncomputable def c356trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9283116242191) c356trrll c356trrlr
noncomputable def c356trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b9c01787ab0e96bd4dd9f0e970d4dd9f871401787abcf0c4d7d9978b0e4e1d9978b0c4b1d997cf0c4b1d9978b0c4d7d997cf0e4e1d997
noncomputable def c356trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xcf0f2ea8bb38b0cbea8bb3cf0cbea8bb38b0f2ea8bb387170e587ab4b9d8e587ab8716be587ab4b9ebe587ab4b9f0e587ab
noncomputable def c356trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9282915764139) c356trrrl c356trrrr
noncomputable def c356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1002655371083) c356trrl c356trrr
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982473777191) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5368713742) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0xc396be563964e1135f0c9af258c912c40170024000), (unpackWindows 10 2 7 0x87b12e74b4a1c5cf0e2c30e94393001c000), c356t⟩
theorem c356tllll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllll.values = true := by
  decide +kernel
theorem c356tlllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlllr.values = true := by
  decide +kernel
theorem c356tlll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1010051940152) c356tllll c356tlllr (by decide +kernel) c356tllll_closed c356tlllr_closed
theorem c356tllrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllrl.values = true := by
  decide +kernel
theorem c356tllrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllrr.values = true := by
  decide +kernel
theorem c356tllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 594965) c356tllrl c356tllrr (by decide +kernel) c356tllrl_closed c356tllrr_closed
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14236403743584) c356tlll c356tllr (by decide +kernel) c356tlll_closed c356tllr_closed
theorem c356tlrll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrll.values = true := by
  decide +kernel
theorem c356tlrlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrlr.values = true := by
  decide +kernel
theorem c356tlrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9556047016173) c356tlrll c356tlrlr (by decide +kernel) c356tlrll_closed c356tlrlr_closed
theorem c356tlrrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrrl.values = true := by
  decide +kernel
theorem c356tlrrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrrr.values = true := by
  decide +kernel
theorem c356tlrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5174108476813) c356tlrrl c356tlrrr (by decide +kernel) c356tlrrl_closed c356tlrrr_closed
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14228887009073) c356tlrl c356tlrr (by decide +kernel) c356tlrl_closed c356tlrr_closed
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7594923149) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trlll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlll.values = true := by
  decide +kernel
theorem c356trllr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trllr.values = true := by
  decide +kernel
theorem c356trll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9542344224486) c356trlll c356trllr (by decide +kernel) c356trlll_closed c356trllr_closed
theorem c356trlrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlrl.values = true := by
  decide +kernel
theorem c356trlrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlrr.values = true := by
  decide +kernel
theorem c356trlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14215683883894) c356trlrl c356trlrr (by decide +kernel) c356trlrl_closed c356trlrr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11392481993510) c356trll c356trlr (by decide +kernel) c356trll_closed c356trlr_closed
theorem c356trrll_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrll.values = true := by
  decide +kernel
theorem c356trrlr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrlr.values = true := by
  decide +kernel
theorem c356trrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9283116242191) c356trrll c356trrlr (by decide +kernel) c356trrll_closed c356trrlr_closed
theorem c356trrrl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrrl.values = true := by
  decide +kernel
theorem c356trrrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrrr.values = true := by
  decide +kernel
theorem c356trrr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9282915764139) c356trrrl c356trrrr (by decide +kernel) c356trrrl_closed c356trrrr_closed
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1002655371083) c356trrl c356trrr (by decide +kernel) c356trrl_closed c356trrr_closed
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982473777191) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5368713742) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 2230477457
noncomputable def c357tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x9ad8009b2e0cad8009b2e000304b166a897100097ac44b500097ac489700002e38a9700002e380000000060026400000600969800006000e680095280
noncomputable def c357tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9ada7c97f409ad98c97f40cad98c97f400eb27c97f4097100097b3c4b500097b3c4bb04cfdf0096ea4dfdf004bb24dfdf000eb18c97f40
noncomputable def c357tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10370279268096) c357tllll c357tlllr
noncomputable def c357tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x97118c9e37c4b518c9e37ca9804cfc74889824dfc748a9824dfc74889804b1c748a9804b1c7480eb2fc97f409adafc97f40cadafc97f4089804cfc748
noncomputable def c357tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x2fef2a3188f40001c25a8f40001c2500018b32a3100324dfdf9800000030a014b527c9e37c9712fc9e37c4b52fc9e37c00000091415
noncomputable def c357tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10381603496828) c357tllrl c357tllrr
noncomputable def c357tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13939983875904) c357tlll c357tllr
noncomputable def c357tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb2c00970bd001e4dfccd5cb2c0035e99001e4bf6ab19b2c00970bd001c4a94669001c4b1548d00018c938550002fc938550e4c00940659b2c0035e99
noncomputable def c357tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x89c44b1a525cb2efefb6e90e967c9a11d0e96fc9a11d9b2e7efb6e9cb2e7efb6e94b964bfaed997344d9aed94b944d9aed99b2efefb6e9
noncomputable def c357tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391216172761) c357tlrll c357tlrlr
noncomputable def c357tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xcb2e7c9a16d9b2efc9a16d97364df815d4b964df815d9b2e7c9a16da9c64dfa52597344cf815d89c44cfa525a9c44cfa52589c64dfa5254b944cf815d
noncomputable def c357tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b5001f85a59712fe3d3814b52fe3d381971001f85a54b518e3d38197127e3d3819710017d3714b50017d37197118e3d3814b527e3d381
noncomputable def c357tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13962666680685) c357tlrrl c357tlrrr
noncomputable def c357tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11666283668773) c357tlrl c357tlrr
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 982473978433) c357tll c357tlr
noncomputable def c357trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x96bc000120e89a40003e5e0e96fef8fb10014000120e2664000120e9712feb85a54b52feb85a54b518eb85a597127eb85a54b527eb85a50e967ef8fb1
noncomputable def c357trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9b5efc9befe9b5e7c9befecb5e7c9befe0ed6fc9befe9b5d8c9befecb5d8c9befe0e8c00962a600544b192ce0ed58c9befe0ed67c9befe
noncomputable def c357trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11657614999134) c357trlll c357trllr
noncomputable def c357trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x976c4cf93be00564df93be89a64dfd78ea9a64dfd78e4b1c4cf93bea9a44b1d78e89a44cfd78e9b5c0099f66cb5c0099f6689a44b1d78ea9a44cfd78e
noncomputable def c357trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x1e7c94a73001c009262b001c4a0344f001d8c94a7300018aa181f0002fe6181f976e4df93be000048a0e03000249c0e030e4c0002027
noncomputable def c357trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5162095580094) c357trlrl c357trlrr
noncomputable def c357trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13975551590142) c357trll c357trlr
noncomputable def c357trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x97367eb970b4b967eb970b4b9401f970b97358eb970b4b958eb970b971000eb8f74b5000eb8f79b2c0004c7fcb2c0004c7f001e4d05897973401f970b
noncomputable def c357trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b944b86d2f0e944cfa9270e964dfa92797344b86d2f9b2f5c29b13cb2f5c29b134b96feb970b9b2cfc29b13cb2cfc29b130e944b1a927
noncomputable def c357trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391403599627) c357trrll c357trrlr
noncomputable def c357trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x9b2c4b189af0e975c2cb530e967c0d9970e96fc0d9979b2efc07537cb2efc075374b964d06d2f9b2e7c07537cb2e7c075370e94fc2cb53
noncomputable def c357trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x4b52fd2c1c797127d2c1c74b527d2c1c79712fd2c1c7cb2e4df89af97118d2c1c79b2c4cf89afcb2c4cf89af9b2e4df89af4b518d2c1c7
noncomputable def c357trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13961943681455) c357trrrl c357trrrr
noncomputable def c357trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10391217270063) c357trrl c357trrr
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8317913715) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10381354042789) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0xbfae7eb63ae4df133efc99f258c912c401f0024000), (unpackWindows 10 2 7 0x4b952d497372cb9b2e5c40e94393001c000), c357t⟩
theorem c357tllll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllll.values = true := by
  decide +kernel
theorem c357tlllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlllr.values = true := by
  decide +kernel
theorem c357tlll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10370279268096) c357tllll c357tlllr (by decide +kernel) c357tllll_closed c357tlllr_closed
theorem c357tllrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllrl.values = true := by
  decide +kernel
theorem c357tllrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllrr.values = true := by
  decide +kernel
theorem c357tllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10381603496828) c357tllrl c357tllrr (by decide +kernel) c357tllrl_closed c357tllrr_closed
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13939983875904) c357tlll c357tllr (by decide +kernel) c357tlll_closed c357tllr_closed
theorem c357tlrll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrll.values = true := by
  decide +kernel
theorem c357tlrlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrlr.values = true := by
  decide +kernel
theorem c357tlrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391216172761) c357tlrll c357tlrlr (by decide +kernel) c357tlrll_closed c357tlrlr_closed
theorem c357tlrrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrrl.values = true := by
  decide +kernel
theorem c357tlrrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrrr.values = true := by
  decide +kernel
theorem c357tlrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13962666680685) c357tlrrl c357tlrrr (by decide +kernel) c357tlrrl_closed c357tlrrr_closed
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11666283668773) c357tlrl c357tlrr (by decide +kernel) c357tlrl_closed c357tlrr_closed
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 982473978433) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trlll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlll.values = true := by
  decide +kernel
theorem c357trllr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trllr.values = true := by
  decide +kernel
theorem c357trll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11657614999134) c357trlll c357trllr (by decide +kernel) c357trlll_closed c357trllr_closed
theorem c357trlrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlrl.values = true := by
  decide +kernel
theorem c357trlrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlrr.values = true := by
  decide +kernel
theorem c357trlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5162095580094) c357trlrl c357trlrr (by decide +kernel) c357trlrl_closed c357trlrr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13975551590142) c357trll c357trlr (by decide +kernel) c357trll_closed c357trlr_closed
theorem c357trrll_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrll.values = true := by
  decide +kernel
theorem c357trrlr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrlr.values = true := by
  decide +kernel
theorem c357trrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391403599627) c357trrll c357trrlr (by decide +kernel) c357trrll_closed c357trrlr_closed
theorem c357trrrl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrrl.values = true := by
  decide +kernel
theorem c357trrrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrrr.values = true := by
  decide +kernel
theorem c357trrr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13961943681455) c357trrrl c357trrrr (by decide +kernel) c357trrrl_closed c357trrrr_closed
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10391217270063) c357trrl c357trrr (by decide +kernel) c357trrl_closed c357trrr_closed
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8317913715) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10381354042789) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2230477477
noncomputable def c358tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xc70aec1b2e8c709cc1b2e8d309cc1b2e84baa0ddaad84ba84b9aad8cf120ddaad8cf80009aee44b480097ac4d3080095e9800304b166a80e6800952800000000060026400000600ce580000600c7080095e98cf104b9aad8
noncomputable def c358tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xc79c0033e5900018c938550002ec938550002eed2a310000009141500018b32a310e4c003324100320dddb904b4aec1df74cf82ec1df744b49cc1df740eb1cc17f380eb2ec17f38cf81cc1df7400000030a01
noncomputable def c358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14502741521128) c358tlll c358tllr
noncomputable def c358tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xd39eed59b11d39dcd59b11c79eed59b11cfa60d99709cfa44af97094b8e0d99709c79dcd59b114b4800fb4f5001e0bf6ab1001e0ddc8d5d39c0094c7d0e4c0094065001c4a94669c79c0094c7d001c4b1548d4b8c4af9709
noncomputable def c358tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x4b4aed1bdbd4b49cd1bdbdcf81cd1bdbd0e95cd58fa9d39eec17535cf8000fb55d0e96ed58fa9d39dcc17535cfa60dd6d2dc79dcc17535cfa44b96d2d0e96ec19d1d4b8c4b96d2d4b8e0dd6d2dc79eec17535
noncomputable def c358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1002283572509) c358tlrl c358tlrr
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14541685735001) c358tll c358tlr
noncomputable def c358trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x4b1c4b98356a5be0dda306c1be0dda306a5bc4b9a3060ed5cc1bafe0ed6ec1bafec1bc4b9a306d32c00972be0e8c00962a6c72c00972bea4f40001e260014000120e2664000120ece7c000120ec15c0001e2600544b192ce
noncomputable def c358trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xd39c0002c3f001c009262bc79c0002c3f0002ee4181f000249c0e0300018aa181f0e4c000202700560dd93b6c72eec1bb66d32eec1bb66c72dcc1bb664b1e0dd8356cf360dd8356d32dcc1bb66000048a0e03
noncomputable def c358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14238969594710) c358trll c358trlr
noncomputable def c358trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xcfa5cd1cf7bcfa400fcf6b4b8dcd1cf7b0e968dec74bd39e0ddc1470e947dac74b4b8c00fcf6bd39c4b9c1470e960dda527c79c4b9c147001e0ce5897001d8c94a73001eec94a730e944b1a527c79e0ddc147
noncomputable def c358trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0xd39eeb689a7d39dcb689a7c79eeb689a7cfa60ba859fcfa44a6859f4b8e0ba859fc79dcb689a70e96eb6d58fd39e8ded3830e95cb6d58fd39c7dad383cfa6ed1cf7bc79c7dad383c79e8ded3834b8c4a6859f
noncomputable def c358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5192327221115) c358trrl c358trrr
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7593800783) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 14260076920253) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 7 0x8376ed17346ec96326ec173044b912c400f0024000), (unpackWindows 10 2 7 0xcfa74e7c79d2e3cf812d20e94393001c000), c358t⟩
theorem c358tlll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlll.values = true := by
  decide +kernel
theorem c358tllr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tllr.values = true := by
  decide +kernel
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14502741521128) c358tlll c358tllr (by decide +kernel) c358tlll_closed c358tllr_closed
theorem c358tlrl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlrl.values = true := by
  decide +kernel
theorem c358tlrr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlrr.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1002283572509) c358tlrl c358tlrr (by decide +kernel) c358tlrl_closed c358tlrr_closed
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14541685735001) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trll.values = true := by
  decide +kernel
theorem c358trlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trlr.values = true := by
  decide +kernel
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14238969594710) c358trll c358trlr (by decide +kernel) c358trll_closed c358trlr_closed
theorem c358trrl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trrl.values = true := by
  decide +kernel
theorem c358trrr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trrr.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5192327221115) c358trrl c358trrr (by decide +kernel) c358trrl_closed c358trrr_closed
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7593800783) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 14260076920253) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3510637217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd33370f133c703100c303003c7cf1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03c30fcc3ff3333cf333f0f83333ccfcf3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 3512237217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230fb0cd3337ccd03c70f100c3c30c0c40cd
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f33cfcf3ccccf33fccfc0f
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4790637217
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc0ffccf3333ccccf330fb0cdc00b0f100c00f10334333
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4792237217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c0c80cdc3340f100c0c30c3c4c3e
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 8630477357
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f33c03ff0330c0ccf03300ccc00cd0c0f800f1000c0300c000340033
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 8630477377
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f833333cc0cd00c0c0c03c403e
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 8630477577
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03343cd30f80f100c0c3c3cf03f1
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccf333f8ffe0cccff3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 9910637217
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc023334fcd3c34ff130340cd03c73f000c733000c3030c3c0cf1
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03cff3003c30f0ccfcfefff8f3e30fbc3efcf8cf3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 9912237217
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3034f0d0337ff000c7f3000c3c30f3c00f1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3ccf33fccf3e3cc8c3e0ccc00f
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 11190477217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0ccccf3033403003c4c3e
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 15030477257
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800068e39ce0000e0c0038075e6d0000003645407b8003e6500003ad79b400d8075af00000000ca04f77800345400000000600f7c800018001f6000ebc2ef4000050d
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe01f377c0038eb5bf301ee00032dc003800dbcb01ee01d5f5c0000ebcd9f3dde002a28c00001b23838dce0000e0df1b800038300015af0e0eef88000bab
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3192100225923) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeb500ea00340018000), (unpackWindows 9 3 5 0x3e3701ef77c4f77c6e7b9ce739c0038000), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3192100225923) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 15030477277
noncomputable def c370tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5fcef79c03d7f7bde700f5fde779c03d7e0bde700f5f8ef79c03d7e01de700f5f8e779c000000000600f5c80001803d7e005e700f5fce779c0
noncomputable def c370tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5a01dd130f56cef344c3d5b7bcd130f56801744c3d5b79cd130f5682f344c3d5a01cd130f568e7344c3d5b39cd130f568ef344c
noncomputable def c370tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054011831372) c370tllll c370tlllr
noncomputable def c370tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3739ce7c007d80039f0003601ce7c000d8e739f03d5a3bdd130f56cef744c3d5b39dd130f56de7744c3d5a0bdd130f56def744c
noncomputable def c370tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5b39ade84f56800b7a13d5a01ade84f568e6b7a101f77bce7c0000000328101f60bce7c007d8ef39f001f73bce7c0000000b815
noncomputable def c370tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3722918384) c370tllrl c370tllrr
noncomputable def c370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054026986572) c370tlll c370tllr
noncomputable def c370tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5a0bdde84f568e777a13d5b39dde84f56de777a13d5b7bade84f5680177a13d5a0bade84f568eeb7a13d5b3bade84f5680777a1
noncomputable def c370tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d5b3bde0f4f56de7783d3d5a0bde0f4f568ef783d3d5a01de0f4f568e7783d3d5b3bdde84f56def77a13d5a005e0f4f56ce7783d
noncomputable def c370tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054027511713) c370tlrll c370tlrlr
noncomputable def c370tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000163807a8ef3e7d01eb3bcf9f407adef3e7d000139cf9b4003de73e6d01ea000f9940038073e6d000039cf9b407a82f3e7d
noncomputable def c370tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5f7bceebaad782f3baeab5e3bceebaad7cef3baeab5e39ceebaad7ce73baeab5e0002ebaad78003baeab5e01ceebaad7de73bae
noncomputable def c370tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943126341006) c370tlrrl c370tlrrr
noncomputable def c370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054111397949) c370tlrl c370tlrr
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054110824353) c370tll c370tlr
noncomputable def c370trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5001cd73aad7cef7baeab5f7bdeebaad400035ceab5f79deebaad782f7baeab5e01deebaad78e77baeab5f39deebaad78ef7bae
noncomputable def c370trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5139dd73aad400175ceab5001dd73aad40e775ceab503bcd73aad44ef35ceab5139cd73aad45e735ceab500bcd73aad45ef35ce
noncomputable def c370trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943141492174) c370trlll c370trllr
noncomputable def c370trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5e01cef7aad40003bdeab5e000ef7aad40073bdeab517bdd73aad40000bdeab500bdd73aad40ef75ceab513bdd73aad78000bde
noncomputable def c370trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab513bcef7aad782f3bdeab503bcef7aad78ef3bdeab5179cef7aad7de73bdeab5e39cef7aad44e73bdeab5f39cef7aad402f3bde
noncomputable def c370trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943141493726) c370trlrl c370trlrr
noncomputable def c370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943225394638) c370trll c370trlr
noncomputable def c370trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab5f39def7aad40e77bdeab5e39def7aad44e77bdeab5e005ef7aad40077bdeab517bcef7aad7def3bdeab50005ef7aad78077bde
noncomputable def c370trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c0e0ead7cef7bdeab517bdef7aad7def7bdeab503bdef7aad78ef7bdeab5f79def7aad402f7bdeab5e0bdef7aad44ef7bde
noncomputable def c370trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943225396190) c370trrll c370trrlr
noncomputable def c370trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ea39cdb3c07adef0fb7000e002eb0c07a80736cf01ea0bc3edc07a8ef0fb7000039f367c0004e7cd9f01ea00032bc07acef0fb7
noncomputable def c370trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf79cebcc003de7cdd7000e39cebcc003ce73af301eb3bcdb3c07adef36cf01eb79cdb3c07a82f36cf01ea3bcdb3c003807cdd7
noncomputable def c370trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965605071) c370trrrl c370trrrr
noncomputable def c370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82297731) c370trrl c370trrr
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944148650974) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944065960878) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xbdef3bdc77b82f7bcef39dc73b8077002f7bce7798ef305e779ce7398e7300e6002c0018000), (unpackWindows 4 3 5 0x1ea7ab40038000), c370t⟩
theorem c370tllll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllll.values = true := by
  decide +kernel
theorem c370tlllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlllr.values = true := by
  decide +kernel
theorem c370tlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054011831372) c370tllll c370tlllr (by decide +kernel) c370tllll_closed c370tlllr_closed
theorem c370tllrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllrl.values = true := by
  decide +kernel
theorem c370tllrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllrr.values = true := by
  decide +kernel
theorem c370tllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3722918384) c370tllrl c370tllrr (by decide +kernel) c370tllrl_closed c370tllrr_closed
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054026986572) c370tlll c370tllr (by decide +kernel) c370tlll_closed c370tllr_closed
theorem c370tlrll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrll.values = true := by
  decide +kernel
theorem c370tlrlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrlr.values = true := by
  decide +kernel
theorem c370tlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054027511713) c370tlrll c370tlrlr (by decide +kernel) c370tlrll_closed c370tlrlr_closed
theorem c370tlrrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrrl.values = true := by
  decide +kernel
theorem c370tlrrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrrr.values = true := by
  decide +kernel
theorem c370tlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943126341006) c370tlrrl c370tlrrr (by decide +kernel) c370tlrrl_closed c370tlrrr_closed
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054111397949) c370tlrl c370tlrr (by decide +kernel) c370tlrl_closed c370tlrr_closed
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054110824353) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlll.values = true := by
  decide +kernel
theorem c370trllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trllr.values = true := by
  decide +kernel
theorem c370trll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943141492174) c370trlll c370trllr (by decide +kernel) c370trlll_closed c370trllr_closed
theorem c370trlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlrl.values = true := by
  decide +kernel
theorem c370trlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlrr.values = true := by
  decide +kernel
theorem c370trlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943141493726) c370trlrl c370trlrr (by decide +kernel) c370trlrl_closed c370trlrr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943225394638) c370trll c370trlr (by decide +kernel) c370trll_closed c370trlr_closed
theorem c370trrll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrll.values = true := by
  decide +kernel
theorem c370trrlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrlr.values = true := by
  decide +kernel
theorem c370trrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943225396190) c370trrll c370trrlr (by decide +kernel) c370trrll_closed c370trrlr_closed
theorem c370trrrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrrl.values = true := by
  decide +kernel
theorem c370trrrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrrr.values = true := by
  decide +kernel
theorem c370trrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965605071) c370trrrl c370trrrr (by decide +kernel) c370trrrl_closed c370trrrr_closed
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82297731) c370trrl c370trrr (by decide +kernel) c370trrl_closed c370trrr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944148650974) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944065960878) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 15030477457
noncomputable def c371tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef000034d43ddf1056b5aa83ddf1ad6b5aa83ddf100015aa8000000000018001ef9000001803ddf100000aa83ddf1002b5aa8
noncomputable def c371tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eff002b5af00001b00075af0000fb002b5af0000fb00003af001eef002b54d401eef056b54d401eefad6b54d401eff00015af0
noncomputable def c371tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846104276) c371tlll c371tllr
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3dde9056b55553dde9000155553dde9002b555501eefad6b5e4501eef002b5e4501eef056b5e453dde900000555000000000d91500000000032813dde90000050d000fbad6b5af0000fb056b5af001eff056b5af00001bad6b5af001effad6b5af001eef00015e45
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 116055038704) c371tll c371tlr
noncomputable def c371trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7056b5e7d00007ad6b5e6d000f7002b5e7d00007056b5e6d000f700003e650000700075e6d0000000eb5e6d00000ad6b5e6d
noncomputable def c371trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef002aa8a700000ad6bcd9f01eef0000a8a700000ad6bc383000050000068e00000001b2383000001d6bc3830000000ebcd9f
noncomputable def c371trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c371trll c371trlr
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x7ad6b5bf30000700eb5bf300007056b5bf300007056bcddf000f7ad6b57d7000070007cddf00007ad6bcddf000f7002b57d7000070000dbcb000f7000757d7000f7056bcfbf01eefad6aa8a7000f700000cb7000f7002bcfbf000f7ad6bcfbf000f7056b57d7
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011936893095) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088420636742997) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0xad6b5056b500eb5002b500075000150000d0000300000), (unpackWindows 4 4 5 0xf701eef0000700000), c371t⟩
theorem c371tlll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlll.values = true := by
  decide +kernel
theorem c371tllr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tllr.values = true := by
  decide +kernel
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846104276) c371tlll c371tllr (by decide +kernel) c371tlll_closed c371tllr_closed
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 116055038704) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trll_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trll.values = true := by
  decide +kernel
theorem c371trlr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trlr.values = true := by
  decide +kernel
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c371trll c371trlr (by decide +kernel) c371trll_closed c371trlr_closed
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 3) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011936893095) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 3) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088420636742997) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c373M : Machine 4 := unpackMachine4 16310637217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3030f0c4cf1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf330fbc3e0ccfc3f
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 16312237217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3c30f0c4cf1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf330fbc3e0ccfc3f
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21430477357
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f803cd0c0f83f0d0cc340f0d0033403f13cf3000f13c3300030003c030cc0cf30030d
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fffc3f3c3fc0c3f3c0fff03f3f0fc33f30c3ccf0f303ccc0c3300ccc33330fcccf3f3
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0xf0c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 21430477377
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcf3e0ccccf30334c3e00c0ccc03c433e
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21430477577
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80cd0f340f100c0cfc3ff03f1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30ff8ffe0cccff3
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 23990477217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcff30ccccf3f0fcc3e33f80cd00c00f10f34ffe
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 1206637257
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x33303308303e003c4003000c3000cd
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 1206637437
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833303080cd0f34c3e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1206637497
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03343cd03080f100c003c0cf03f1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cccf3333ccffe03f8cfe0ff8c33
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 2487117217
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c333003ccfe30f8f3e3ff83cd0fc40cd0fc00300cc00f003c40c2
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 15287117217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3cf80c230f83330334ff003c4f3000c0c3033c03cd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1208237257
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd30f34c0cd30fc400cd33334c0f1333c43f0c000c0330c003c403f1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330fccc03330f3fb3cfe0cccc30fecc3fb333e0c0fb303ecfcf80cfe
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1208237497
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3333f8ffe0cccc3e0f340f203c403030f0f3c0334f3e
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 2488717217
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3fc4cf10fc40cdcfc30f00fc333000c303003c00f1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c3333ffbffe303ff3e33fbc3e03c8c3e3cfbcfe
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 15288717217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfcc3e0f34fcd03c8f3e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1079133257
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230f83fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1208733257
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e33fb3fdc3f43fd30cb03d03c70f1333003030c0c0cc0c40fd
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1079133277
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1cfc4ff1f3c70f133c43f1f333c0c33330f000c00f030300f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8033f0fb03e30f8cfefff73fd3ff7cfdc3f4cfd0ff7002
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 503933277
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230f80f100c0c30303003d
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 567933277
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03e30f80fd00c0c0c03c7002
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1207933277
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c43f103f7ccc03c7c0c00c0c0c3330cf1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfec0f8c3e3ff7ffdc00bc3e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1208733277
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdffc40fdcfc7cf10fc4ff1c3c7ccc03c7c0c00c0c0c3330cf1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f8c33c3fbc3e03f8cfec0fbffdc0cb3fdf3f43fd3ff4c3e
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 505533277
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d03c4cf1f3c7c0c3333cf000c0cf03033ccc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0f8c3ef0f8ffdfff7cfd03f4cfd0ff7032
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 569533277
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30cfb3f230f8f3eccc80fdc0c8f0c00c0c0c03c70f2
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1209533277
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40fd33f4ff1f3c43f1ffc40f13f33fcc33300303033c0cf330cf1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf3cffbcfe0ff8ffec3f8c3ef0fb0323ff7ffdc0f8cfe
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1207453297
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c40fd330830c00c03303030f0c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf33330f8f3ec0cc0f3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1207773297
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0cc33e3cfb3333f080fd3308f0c00c0c0c03c4c3e
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3830493297
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0fd00c0c0c03c4c3e
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 16630493297
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff3f40fd33f7c0c00c0c0c03c4c3e
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15415453397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c0c0c30c40fd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 15417053397
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103f7c3103c4cf13333ccc00c0c0cf030c31
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0f803ff3f7c3230f8c3f
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1079133457
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3c31f3c0c3c00c3c3033c3c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230f83fd03f4cfdf3f4ffd
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 10295933457
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f40f103f7c3c00c0c3cf0c7cfd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 23095933457
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c3103c43f1f0f0cfc00c3c3030f3cfc
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0fe33fbcfefff7c02f3f43fd3ff4c3e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1208733457
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3fbffdf3f43fd3ff7c32
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 10297533457
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc7c3dfcf40f1fff3c31fcc7cf1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32f3f4ffdfff7f32
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe3cfbf3ef3f8ccf
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23097533457
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f40f1fff3c310fc4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffdf3f43fdfff4cfe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1079133477
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33f3cfc03c4c3c00c0cf0f3c3c3c
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0fbffdf3f43fd3ff7c02
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 10295933477
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30f80fd00c0c3c03c7c02
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23095933477
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f103f4cfd33f3cfc00c0c3cf0f00f1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f30fbc3e3ff7ffdf0080fe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1208733477
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4cfc00c0c3cf0f3cfc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e3ff7ffdf0cbc3e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 10297533477
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbff230f8f3efcc80fdf0c8f3c00c0c3c03c7cf2
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23097533477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f103f7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33fbc323ff7ffd30fbcfe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 9590493497
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4c3ef00c0f100c0c3030f003d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 10870493497
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0fd00c0c3c03c403e
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 23670493497
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccfe30f80fef00c3f103f4cfc00c0c3c03c43fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 10230493497
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00f130f4c3cf0f0cf000c3c30f3c0cfc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc33f03c3fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 11510493497
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff30cf80fd30f8f3c00c0c3c03c4f3e
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 24310493497
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f4ffc00c0c3c33f00f1
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 9016733597
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0cc40f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0f033fccf3fc8ffd33c8cfd3cf40fd0ff4c3e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 11702493597
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403030f00fd
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 1079141217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8ffdf3f43fdfff40fd30f7c3df0c403033c3cf003c4cfd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 1335461397
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c7c0c00c30303033c31
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f800f303fc0203f4cfdf3f4c3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 3895461397
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f800f303f00233f7cfd000bc02
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 10295461397
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0c0cf0300f1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3e000bc0200fbc3e
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 14135461397
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0203f4cfdf3f4c3e
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 15415461397
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3e03f7c0200ffc3103c7c0c00c0c0c30c4c3d
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 21815461397
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3ef0f40f130f7c0c00c0c0cf0c40fd
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 23095461397
noncomputable def c431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f0cf0c7c0c00c03303030f0c
noncomputable def c431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3df3c43f130f4f3d
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c431tll c431tlr
noncomputable def c431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80c2f30bc020ff4ffdfff7f02
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe3cfbf3e03fbcfe
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tll.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tlr.values = true := by
  decide +kernel
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trl.values = true := by
  decide +kernel
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 2615461597
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c0c3cf0f3c31
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333cc3e03f70fdf0080cf
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 3895461597
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cf130f7c3df0c40f100c0c3cf0f0cf1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0f80cf333f03ef3f7c0200f8c3e
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 9015461597
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03d00cf4303d3c3c7f0f13c0f7f031003c7f03c000c0f03c3c0c430f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff03e0c0f8f03e0c33cf0fdfc3f400fd3ccf7f33d0c3f7f002
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10295461597
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdf0f7cf130f4f3dfcc7f3cf0c7c3c00c0c3c3cf00f1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff3e0cf8f3e033fcc230f8302f3f7c02fc0bc3e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14135461597
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff008c3e03fc0f130f7c3c00c0c3cf0c40fd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 15415461597
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3e03f7c0203fc0f130f7c3c00c0c3cf0c7c3d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 16695461597
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef3f7c02f0f80fd30f7c3df0c403030f3c3c03c4cfd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21815461597
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff33f80ff33ffc020ff4ffdfff4c3e
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23095461597
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f0bfc230fbf023ff7ffdf00bcc2
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fefcf8cfef3f8ffe
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 7735941377
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff002000f8303e003c4303d000c0300c3c0c400fd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 7735941397
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0020c0f8000f003c4303d000c0300c3c0c400fd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 7735941577
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f4f03d00fc4303dfc0f4f031fc0c4f03c000c0303cfc0f000f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0fe003f830fefc3fbf3fdfc00833fdfc3f403fd3cff4303e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 7735941597
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x96950000000ca0400046432816ddb28ca371b76ba328dc001b28ca3700db80002816dda0a3a371b7680ce8dc001a0a3a3700004a32180000000006000003a32180001a033a370006ba328dc
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbb6f47473240dbc651cc9bb6e6747326edb8014cb9036e67473240dbd1d1cc96ddb28caeb5b76828ebad6ddae8caeb4006ca32ba5001a0002e94006ba32ba56dda033aeb6edb8006cb9
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73701013) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6df20a39719b7cba325c66df20002868002ba3248e000b28c9239b7c80ce5c66dca0000c080dbc64b6e5bb6f192db940dbd1cb6e5036e672db96edb99cb6e5bb6f472db94002800048e
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x36e0051d9eedb8014767036f19464deedbd1d1937000119464deedbc651937000147464dc0db99d1937bb6e67464deedb80067176df200029480db8006717000067464dc0dbd1d1937
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888923887046) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220091247817) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa4a32746519468e899d1051c03380030000), (unpackWindows 5 3 5 0x5db7036edbb40068000), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73701013) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888923887046) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220091247817) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 10295941217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f7c3d03f40f100c3c3130f7cfd
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 11959941217
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00f30f40fd00c3c3103c7c02
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 12599941217
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40f100c00f0f0c43f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfe0ff7c0230f8033
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20535941377
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33d0ccf4f33d0c0f7f0f1033c7f03d003c4f031fc0c4f0cc000c030ccfc330f0f1
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03ffccf8f03f0ccfbf03e00cf8f33efc008fcfdff3f40cfd3c3f7f0fd0f3f4303e
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20535941577
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fd003f4303dfc0f4f0fd003c4f031fc0c4f0fc000c030fcfc3f00ff1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fcf3fe00ff833fefcffbfffdfc0083ffdfcff40ffd3fff4303e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 23095941217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f100c3c3103c4c3d
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcc3e3ff7ffdf0080fe
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 24759941217
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7f3100c0330f0c40f1
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bffdf00bcfdfcf40fd33f4ffd
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3fbffe0f0cf3eff08c3ef0fbf3e
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 25399941217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff43f130f7c3100c03f003c7c3d
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcffe30f8cfe0fcc0ff
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 440741537
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ffc0ff0ffcf0c40fc33f0c3c00c03f0f0f3cfc
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc03f0c8c3e33f83fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 440741577
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0c3cf0f03f1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f8cfef3fbc320ff4ffdfff4c3e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1080741337
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x328100016b0ca0400ac712b6c0001895ad5000aa712b6c05760000a0415de238934aeda9c470f015d8138914000000006000004ad6180aeca0027072bb6c711c3c
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdb5e04e232f6d7e2388cbaeda9c49f6abb6c7127dad94e000120ebb28000382000a000163800acad6dad00016b2ea5400a8000dad05778959b64002cad658e
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47765) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x311c013895ad895a38927128e229c440048000), (unpackWindows 5 3 5 0x2bb002b5db6bb28000), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47765) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 1080741357
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c0cccf3300f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c3ef0f8cfd3cf7f3d03f7cfd
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 1080741377
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33dfccf7f03dfc3c4303d0ccf7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33efc0cc333e0c0fbf03e3ccf8fcfdff3f40cfd3c3f7f0fd0f3f7f032
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 1080741537
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cfc3230f8cfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 1080741557
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8ffdf3f43fdfff40fd30f7c3df0c403033f3cfc03c4cfd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1080741577
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0cfcf3f03f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffef0c8c3e0ff4ffdfff4cfe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1208741217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc323ff7ffd30fbcfd03f4cfd30f4030f0c40f1f0f43fd
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1337061397
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d0fc4ff1ffc7cccf0c70f000c00f033300f1
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f33fbcfe0c3fffdf0c83fd33f7cfd3ff4c3e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 2617061397
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0f30fb0fdf0c830f30f40f1c3c7ccc00c0cccf0c40fd
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 3897061397
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f43f130f40fdf0c4cccf330ff000c03f0ffc00f1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cffe30f8cfe0c3f0f20fcbc323ff7ffd03cb3f2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 10297061397
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c00f03330fcc
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3cbff200fbc323ff7ffd00cbf32
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 14137061397
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3333ccc00c0cf0f3c3c31
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30f833f3cffffdf3f43fd3ff7c32
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 15417061397
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c0cccf3300f1
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e33f7cfdf0cbc3e
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 21817061397
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7f3d03f7c3dffc4c3d3cf40f1f0c7f313f300303333cccff33cf1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f8f3efcfbffe30fbcf2ffcbc323ff7ffdfccbc3e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 23097061397
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ff33c31fcc7ccc00c03f03330fcc
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbf323ff7ffdf0c80f2
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfefcf80fe33f8ffe
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 2617061597
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcf30fb0fdf0c83cf30f40f1c3c7cfc00c0cfcf0c40fd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 3897061597
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfdffc4c3df0f40f10fc7cfc00c0cfcf0c4ff1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf33fbcfe0f3cc3e03fbffd0ff4ffdf0cb0fe
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 9017061597
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf4ff3dfc0f7f3f10c0f40f3d0cfc7f031003c7f0fc000c0f0fc3c0c4f3f1
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff0fe0c0f8f0fe0cf3cf3fdfcff7f0fd003f4f0fd0cff7f032
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 10297061597
noncomputable def c473tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff3c31fcc7cfc00c00f033f0ffc
noncomputable def c473tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfcf40fd33f7c3d0fc7ff130f4f3d
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c473tll c473tlr
noncomputable def c473trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230f83323ff7ffdf0cbf32
noncomputable def c473trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3cfbf3e33f8ffe
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tll.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tlr.values = true := by
  decide +kernel
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trl.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473trr.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 14137061597
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0c8c3e0ffc0f130f7cfc00c0cfcf0c40fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 15417061597
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0c8cfdf3f4c3ef0f40f130f7cfc00c0cfcf0c40fd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16697061597
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c40f100c0cfcf3f0c3d
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffcc3e3ff7ffdf0c8cfe
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 21817061597
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf0c40f100c0cfcf3f03f1
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffe0ffcffff0c8c3e0ff4ffdfff4cfe
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 23097061597
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7c3103c4cfc00c03f0f3f03f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffcc3e33fbc323ff7ffd0fc83fe
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 7737541377
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c83c3d003c4303d003f4fc313ccc43f0c000c0330c3c0c4ff31
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0f0f8f0cf3f33ffff20c0fbfcf2ffccbf0f2fcfc80c3e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 7737541397
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f032ff0c83c3d003c4303d003f4fc313ccc43f0c000c0330c3c0c4ff31
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0303cf0cf3f33ffff20c0fbfcf2ffccbf0f2fcfc83c3e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 7737541577
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf1fc0c400f1fc3c7f33c000c0333c3ccf0f031
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f400fd0c3f4f33d0c0f4f03dfc0f7f33d
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e3cff7f3fdfc0c803fd0f3f4fcfdff3f433fd
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ffcfe3c33c3cfefccf830fe033f8fcfe
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 7737541597
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbb6e0000a040000003281001b28ca371b76ca328dc036e0000a05b7680ee8dc001ae8ca3700004a32180000000006000003a32180001a03ba371b76ba328dc
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdb9dd1cc9bb6e7747325b76ba32bad6ddb28caeb6edb8007cb9001ae8cae94006ca32ba500000025a540004649695001a0002e95b7680eebad
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73675393) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae8c9238002ca3248ebb6e0055b95b728000382000a00012380dbc64b6e5bb6f192db940db9dcb6e5bb6f1947325b768000bd5bb6e772db940db80156e5
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xdbc651937bb6f19464dc0db9dd1937bb6e77464dc0004651937036e001dc5eedb80077176df203b9719b7cba325c66df328c97180001dd1937
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888846088862) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58995317961) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x128c9d1946513ba203b80038000), (unpackWindows 5 3 5 0x5db7036edbb40068000), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73675393) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888846088862) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58995317961) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 10297541217
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdf3f4ffd03f4f3dfcf4cfd30f7cf1ffc7f3100c3c3103c7c3d
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fcfefffbccf3cfbc3e0cfbff2fccbcf230fbf3e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 11961541217
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f40f100c3c31fcc7cf1
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8ffd03f4cfdf3f7ffd
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffe000ff3e30fbc3e3cfbcfe
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 12601541217
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f1ffc4c3dfcc40f100c00f0f0c7cf1
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323ff7ffdf0cbcfdfcf40fd33f43fd
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfe3ffbffe3cfbf3effc8c3ef0f8cfe
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 20537541377
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4ff3dffcf7f03dfcfc4303d0fcf40cf1fc0c400f1fcf3000300cf30f3cc3c0c4f3f1
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc3f8f0ff3fcf80f3e0fcfbff3efc0c8f3fdfcff4fcfd033f43cfdff3f4303e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 20537541397
noncomputable def c487tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb7000ef854be5b7000ef8546ddb784e13834be5b784e13834036f984e138346ddb73be13834be5b73be138340000000000180000003be131800000084e13180036f93be13834
noncomputable def c487tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x9c2696956ddb700000a9d000009c2632810000000009695000007c269695001b70000028100000000032810000d84e1385cbb6f500000281cb6f500000281000007c263281
noncomputable def c487tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 55835555932) c487tlll c487tllr
noncomputable def c487tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6ddb784e1b6adbe5b784e1b6ad6ddb73be1b6adbe5b73be1b6ad036f93be1b6ad6ddb7000fb6adbe5b7000fb6ad0000d00000ba50000d3be13ba50000d84e13ba5036f9000fb6ad
noncomputable def c487tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1b701df0ccd6ddb784e135c1be5b784e135c1036f984e135c16ddb73be135c1be5b73be135c16ddb7000ef5c1be5b7000ef5c1036f9000ef5c1036f93be135c1
noncomputable def c487tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60445304141485) c487tlrl c487tlrr
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3348798885595805) c487tll c487tlr
noncomputable def c487trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6df2d7c270bedbb6ed9c270bed6df2d01df0bedbb6ed7c270bedcb6ed7c270bed6df2d00007bedbb6ed01df0bed001b79c270ccdbb6ed00007bedcb6ed00007bedcb6ed01df0bed
noncomputable def c487trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xbb6eb01df0dcecb6eb01df0dcebb6eb00007dbecb6eb00007dbe6df2b00007dbe000050000048e000053be1348e6df2d9c270bed6dea500000382036e5000003820000584e1348e
noncomputable def c487trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3578831363836909) c487trll c487trlr
noncomputable def c487trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1df09b7000009c2709b7bb6f500007797cb6f500007797001b700007797bb6eb9c270dcecb6eb9c270dcebb6eb7c270dcecb6eb7c270dce6df2b7c270dce6df2b9c270dce
noncomputable def c487trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1b79c2709e7cb6ed9c2709df6df2d9c2709df001b77c2709e7cb6ed7c2709df6df2d7c2709dfcb6ed01df09df6df2d01df09dfbb6ed7c2709dfbb6ed9c2709df
noncomputable def c487trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3297353798715871) c487trrl c487trrr
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1934225668246990) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1887573576909) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x84e133be139c2707c27001df0000ef0000700000), (unpackWindows 11 4 5 0x36f9be5b76ddb7001b7cb6f5bb6f56df2dcb6edbb6ed0000d00000), c487t⟩
theorem c487tlll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlll.values = true := by
  decide +kernel
theorem c487tllr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tllr.values = true := by
  decide +kernel
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 55835555932) c487tlll c487tllr (by decide +kernel) c487tlll_closed c487tllr_closed
theorem c487tlrl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlrl.values = true := by
  decide +kernel
theorem c487tlrr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlrr.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60445304141485) c487tlrl c487tlrr (by decide +kernel) c487tlrl_closed c487tlrr_closed
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3348798885595805) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trll_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trll.values = true := by
  decide +kernel
theorem c487trlr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trlr.values = true := by
  decide +kernel
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3578831363836909) c487trll c487trlr (by decide +kernel) c487trll_closed c487trlr_closed
theorem c487trrl_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trrl.values = true := by
  decide +kernel
theorem c487trrr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trrr.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3297353798715871) c487trrl c487trrr (by decide +kernel) c487trrl_closed c487trrr_closed
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 3) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1934225668246990) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 3) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1887573576909) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 20537541577
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f433fd003f4303dfc0f4f0fd003c4f031fc0c4f3fc000c033fcfcff00ff1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fff80ffe0fffbfffe0c0fbfffdfc0c83ffdfcff40ffd3fff433fe
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 20537541597
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e6a0000a040db8000281caf203be35000680ef8dc001b38ce371b7cbe338accaf338ce2b00004e33180000000006000003e33180caf2f8ce2b1b7cce338ac
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bc80ef5c56df203bd714006ce33ba55e56001f2f6f958007cbdcaf20002a740068000ba50001198ca040000009695000119a5a54006be33ba5
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x335280003826dca0000e09795c671ccdbe5719c73340dbc671ccd5e5677c7336f959df1ccd6df2f8cd7172bcce335c56df338cd7140db9df1ccd
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f95c6719e7036f19c679d7959df19e7be5677c679d795c6719e7036e001de5c0001df19b7000af8cd238002ce3348e5e6a001de5c00046719b7
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486639142341) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cdf19c6713be203bc0038000), (unpackWindows 8 3 5 0x6df395e40dbaf35001b7cad7958000), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486639142341) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 23097541217
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d00c3c3103c7c3d
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fccfefff7c3230f83fe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 24761541217
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff40fd3cf7f3d33f4c3df3c7ff1fcc40300cc3c3103c7c3d
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0f0fcfffcfbc3e3cfbff2fccbcf230fbcfe
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 25401541217
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f100c03f0f0c4c3d
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33f8ffefff7c3230f83f3
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 2615477577
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f4ccfd003f40cf1333c4c0fd003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0ccfb333ecc03f3cc20c0f80cc20c30b30c20f30b303e
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c494M : Machine 4 := unpackMachine4 2617077337
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c4c0f1003f4c0cc000c03330cccc0c031
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f303e333f730320c0f8300f
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 2617077537
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3f300f0cf3c303e33ff730320c03cc0fd003c400fd303f000300cfc333f0300c40ffd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 2681397217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f703d3fc7ff103f43f133c7cf103c4030c0c3031c3c73f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300ccfef3f8c0f03f8c3ef0fbffdcff4ffd30cb0fe
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 3321397217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff1c0f70fdcfc70f10fc703100c3c3003c4ff1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fcfe30cfc0fc3f8c3e03fbffdcff4ffd30c8cfe
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 15415477397
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff008c3e00ffc3103c7c0c00c0c0c30c40fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 15417077337
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c4fc313ff30f0313ccc4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3ffffc8303e0f0fbf0f2ff3cbf332fc0cbfc32ffccbf3f2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 15417077377
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd0f3f4f0fdfc3c400fdfc3f7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f0c0fff03f0ccfc333e3ccf8303eff3f7f032fc0fbf33e
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 15417077397
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf103f7c3100c0cccf3300f1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0c8c3ef0fbc3f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 15417077537
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b56fccf2d2375bf33cb46adb99e66b2eb6e6799ac046f99e66b011b80077946ada77e66b00004f33180000000006000003f331806aea001de52eb69df99ac
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x666328100000026255aba8000281046e0000a0400000032815b5603bf35000880efcdc8dd73ccf2d00001df99c4000199e6710008cf33cdc
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569222507700) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23728000382000a000123aeb6e6795cd046f99e57357528000382bada77e573411b9df95cd6ada001d6f6eb680075bd6ada77e5735ab6e6795cd
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16d5cf336e78dd73ccdb9e37580ef6e75b56fccdb9e375bf336e70022fccee9c008cf33ba7000b3ccd2396d58000a9f00220002e9d6d580ef6e7
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737358990) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107387029) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e4efccf337e6603bc0038000), (unpackWindows 8 3 5 0x46ed5d4008dd6d6adb1bad6d58000), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569222507700) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737358990) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107387029) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 15417077577
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff400fd3c3f7f0fd3c0c7f031000c0f0fcfc3f000f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc303ffc0fc33ff0cff8f3feffff7f0320c0fbf3fe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 15417077597
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc3230fbc3f33f40f103f7cfc00c0cfcf0c7cfd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15481397217
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c4cf100c3030f0c7cf1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3ff0f8cfefff7c3230fbcfe
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 16121397217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c7c3d00c3c30f0c40fd
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0c8c3e33fbc33
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 16695477597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30fc0fd00c0c3c03c7c02
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 16697077597
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbcfd0ff4ffd03c40fd00c0cfcf3f0cfd
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3ff0f8cfef3f8cff
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 18358517377
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0fd00c0c0c03c403e
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 18358517577
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03f43fd3ff40f100c0c3cf0f03f1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc0303f8cfef3f8c3f
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 18998517377
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30cf80fd30f8fcc00c0ccc03c4f3e
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 18998517577
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff7ffd03c43f100c0cfcf3f00fd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff8ffefffbc3f
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 20535157357
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f103f40cc00c0cf03fc03cc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcffcc3f3f08c3ec0ff0ff
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 20534837377
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c08c3e03c403003300fd
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 20536437377
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80fd33f40f100c00cc3330cf1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfff3ef0f833e3cf8c3f
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 20662517397
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f830303c403003300fd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 21302517397
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f8ffd30f8cfd3fc40fd0ff4cf13f300f1333003003c00cc0f303f1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffffe0ccfcfefcf8cfe3ffbc3f
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 20534837577
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 20536437577
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f103f4cfd0ff0ffc00c00fc33f00f1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ff8c3f30f8cfe0ffbc3f
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 20662517597
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83c303c403003f00fd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 21302517597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40f10fc40fd33f03fc00c03f003f0ffc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f30f8cfe3ffbc3f
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24438517257
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d03f4cfd0f300f100c30300330cf1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3ff0f8c030f0fc3f
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 24438517277
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f83c330fc0fd00c00cc03c403e
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24438517457
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd30f40fd33f40f133c40fc00c30300ff3cf1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0fbc030f0c0ff
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 24438517477
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c4c3e
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 24502517217
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03f403003c4c3e
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 25078517257
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3f73fdc3f703d03f4cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 25078517277
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33f4ffdc0f8cf13fc4fcc00c0ccc03c40fd
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffef3fb3fe0fcc0ff
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 25078517457
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff40fd33f7cfd3ff00f100c3c3033f3c3d
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 25078517477
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8ffd30fbc3e03c40fd00c0cfc3ff0cfd
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 25142517217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffd30f80fd00c00f133f4c3f
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1334709297
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003300fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 2614709297
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a096ddbb406825afde1872096bf78550c00099b500000025a561828003a99860a0025b5790c000028154380026130d0c0000281019496de0d00000000180c14c00006000030009834871496de0d00000003281
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe2a004b717e1c80000c2732a004b717f8a80133e625438dbb5508ca80133e6201a0000309f90d812dbbee43004b5e58d0d812dbbec16a000123a1828000302000004b4c08002800048e343004b5e5800336ed542
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2321469372141) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b6e04b40048000), (unpackWindows 12 3 5 0x5439c860d0c4390e2a06540068438a0194001a1828000), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2321469372141) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 3894709297
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c230f80fd00c00cc03c4002
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 7734709297
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003300fd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 9014709297
noncomputable def c536tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32f096d60d30bc0009834000c96d60d0003000983400000000600cbc0000180c2f00000600cbc0009834
noncomputable def c536tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc005970400025af999000156be6640000003281000d56d60d0cbc55b5834c2f156d60d00000009695
noncomputable def c536tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3349040289844) c536tlll c536tllr
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x196000e784065d5b56cd5e1756d5b35785a5b56cd000096d5b34065a5b56cd000156d5b3406580096cd32f156d97070bc55b65c1c2f096d97070bc00165c1000c96d9704cbc25b65c1000d56d970578580096cd
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875099678145) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2604b6af8cbc36ad7aec2f0dab5ebb0bc012d7ae000c04b5eb8cbc012d7ae000cdab5eb8cb9800048e0000dab4c08002800048e5e1756be784065a5af9e15e1696be784065d5af9e1000004b4c0b0b9800048e
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e20dab6d5d788012db5701a0dab6d5d7880000b275e16dab71680680000b2701a004b6d5d785812dc5a5e160003168065812dc5ac2e6dab6afb0b9812dabe0026dab6af8cb9b6adabe01960003168065b6adc5a
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874429733566) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616384113121) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2adaa5b56d5a04b40048000), (unpackWindows 6 3 5 0x30bc19785e16032c0030000), c536t⟩
theorem c536tlll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlll.values = true := by
  decide +kernel
theorem c536tllr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tllr.values = true := by
  decide +kernel
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3349040289844) c536tlll c536tllr (by decide +kernel) c536tlll_closed c536tllr_closed
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875099678145) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874429733566) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616384113121) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10294709297
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c230f80fd00c00cc03c4002
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 14134709297
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003300fd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 15414709297
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f43f130f4cfd33c4c3103c40cc00c30300f33cf1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00ffc3e03f83c2fff7c0230f8cfe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 16694709297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f103f4cfd0f300f100c30300330cf1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfe0f08c3ef0f83fe
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 20534709297
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fccfe0f08c3e3ff80fd03c43f1033003003c03f00f303fd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 21814709297
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c3e03c403003300fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1334709497
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28fa4db37b40000000ca040034db37b433e896cded28fa25b37b433e936cded0cfa00097b4a3e80025ed28fa000018000000000600cfa0000180000c0025ed000325b37b4
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e0025b75f4780096dd7d1e96aef44067cdabbd17d1f36aef440678003bd17d1e000ef4400025b36c5000096ae2640004dab899000136cdb14067a5abbd1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38549) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b66d9ae33eed9b66b8cfb812d9aea3ee0001238008812d9aea3ee04b66b8000366d302000a0001239f47cdb36dd7d1e96cdb74067cdb36dd000004b4c08cfb800048e
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19ed9b693df47b66da4f7d1e000289c067812da4f7d1e04b693ccfa366d5bea3e8d9b56fa8fa012d5be000c04b56f8cfa012d5be000cd9b56f80678000a27
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816347658670) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27822601949) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9a5b36cda04b40048000), (unpackWindows 6 3 5 0x28fa19f47d1e033c0030000), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38549) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816347658670) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27822601949) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2614709497
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe4700000a040000003281e47976de33391e25b78cc347976de330d1c0000281e47800263300035db78b43478002633000300098b4000000006030530000180000c96de2d0d1e25b78cc
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a296bf7863c8a5afde101a376ddb5638280096d5000176ddb563c8ddb76d5347176de6d4d1c25b79b5e47096de6d4d1c00099b58e0a000ea640005daba99e47000266d791c5db79b5
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38549) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe46adbb6eb8d1d812dbbe002adbb6eb8d1c012d796e47004b5e58d1ab6edbae000a0001238000012d3020000dbb4c0a3c8ddabaf18f2296ddbb4068ddabaf18e0a0000c0b05a800048e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68b6edc5f8f22dbb717c068812dc5f01a2000309e3c88000c278f2204b717e3c88133e6201a2dbcf98b91e36ed5c6000cdbb5718d1e36ed5c601a204cf98a3c8b6f3e62
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3924930255806) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28091053805) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edba5b76dda04b40048000), (unpackWindows 9 3 5 0x723c3479c8e0d1c479101a2001a3828000), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38549) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3924930255806) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28091053805) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 3894709497
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e303f3c2c0083c23f0b0f103f70fc00c00fc03c70fd
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10294709497
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30f80fd00c00fc03c43c2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 14134709497
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6e3cb6390d1b80038e4bc6e000e390d1b8f2d8e4000c00262f00030f358bc00000000602f158000180346e000060000337358bc
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x688003cdd8de2000f2b40000f357cd0000dcd5f340000f2d999bc6edcb6390000000328100000025e54000372d999
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900793030884) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x346e01e5b180098079ab6002796e6ad800300796c6000004bcc0800066af3028de23cb7374068b72dcdd8de2dcb7374002800048e
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68e5b9bd78de201e6ede378e5b9bb701a201e6f5e378800058f000d96e5b18d1be5b96c6bc6f96e5b180688000ba7
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197878982) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067421405) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b900f2dcd479ab72d1e5a00240018000), (unpackWindows 6 3 5 0x2f1b9a378de203440030000), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900793030884) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197878982) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067421405) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15414709497
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f43f1f0f4cfd33c7c3103c40fc00c30300ff3cf1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffe0ff8ffe30ffc3e33f83c2fff7c0230fbcfe
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 16694709497
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd0fc40fdf3f40f133c40fc00c30300ff3cf1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f8c3ef0083c2f0f83fe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 20534709497
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 21814709497
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 23094709497
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe03f8cfe3ff83c203f43fd03c403003f03fc0fc4c3e
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 2679189217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0f100c003103c403d
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc3e0f0b3c23f0b003
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 3319189217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fdc3f40f100c0c3000c70f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfc2c3083c2cf08c3e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 3895189217
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3e03f403003c43c2
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 5239189217
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3c200c00f103f4c3e
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 5879189217
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8033003c0fd00c0c3003c43c2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 9079189217
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7f3103c70f10cc733100c0c31f0c4f31
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec00f00fcf08fc2330bcc20f0bfc2
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 9719189217
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 15415189217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe30f80fe0ff8ffd33f43fd30f403003c43f103f43c2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 16695189217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 18039189217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08c3e3ff7cfd0ff7ffd03f7cf10fc40f100c303033c4cfd
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffe33f83fefffbc3f
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 18679189217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08c3e0ff4ffdfff40fd33f40f100c3c300fc7cfd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef0cc0ff
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 183989217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3e33f8ffe03f43fd00c00f10fc43c2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 823989217
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff43f100c00f133c4ff1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfe30fbc3e33f83fe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1336309297
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec03cff20fcb3f2ffcb0f103f7ccc00c0ccc03c70fd
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 2616309297
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfc940000a065f68ef993c6cbe000e550003800993c000000006014538000180d14e00006000768ef993c
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e43be5fd5b2d0003add01e43bc7ba65a28003b9d0000000ca040000009795928a000ee765f90ef1ea9
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042871747201) c567tll c567tlr
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb6401df59c0790000d273b6401df59fed90075fea6cbf7cbdb28ed90075fea97e4000143ff2e8077cc63cb401de258f2e8077cc6000a000123a4a28000382968a0000e08000012f382fc9401de258003df2f6ca
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2609476769781) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef900ee00240018000), (unpackWindows 13 3 5 0x365f3cb52fcbed91db201e52fb4076fe4a000f2d164a28000), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042871747201) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2609476769781) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 3896309297
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8c3ecfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 7736309297
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f230f80f100c0c3033300fd
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 9016309297
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32dcc6b19540000000ca04003c6b19543b723ac65532dc8eb19543b731ac6550edc8003954cb72000e5532dc800018000000000600edc8000180000e00264f00038eb1954
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb731ad9b240768003ae5cb723ad9b24003c6b66c93b731ad9b2400380166c9000e3ad9b24edc800a6c900003ac6a7400046b1a9dcb720029b24edc8eb66c9
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38805) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb7201d62d8003d6358b66e5a00032a800380758b63b7201d62d8000012f382000158d4e08076c6b1ae501da3ac6b95b968eb1ae56e5b1ac6b94002800048e
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e558d6d1db995635b4701e40002c9c0790075b476e6401d6d1c076d635cda6e5b58d73680768075cdacb7358d62d80768000cda6e5a01d7369b99000050f
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021353089206) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895825423077) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d403ac6b11d6200240018000), (unpackWindows 6 3 5 0x32dc9db96e5a03b40038000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38805) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021353089206) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895825423077) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 10296309297
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40f10fc40fdffc0ccc00c3c30f3c0fcc
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cffec03f0cf30f8cfe30c8f320fc83fe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14136309297
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb03f3fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 15416309297
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c3c303330fcc
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcfc4ff1ffc40fd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff230f83f23ff7ffdf0cb3f2
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 16696309297
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc83f23ff7ffd30cb3f2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 20536309297
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcc3e0ff43f2c0fcfcc03c4ff000c0cf033300fd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 21816309297
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0fff3f83fe30fbc3e33f8ffe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1336309497
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe96adf10003cdab7c4a3e896cded0efa4db37b4a3e936cded0efa00097b4a3e80025ed28fa000018000000000600efa0000180000e0025ed0efa25b37b4
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7780096dd7d1e0025b75f47a5abbd101df36aef45f47cdabbd101de000ef45f478003bd100000025a5400025ab89d000136ae274077a5abbd1
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3beed9b66ba8fbb66d9aea3ee0001238efb812d9aea3ee04b66b80003571382000a0001239f47cdb36dd7d1e96cdb74077cdb36dd000004b4e08efb800048e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f47812da4f7d1ed9b693df478000a2701de04b68bc077b66da2f3be8d9b56fa8fa366d5be3be804b56fa8fa012d5be000ed9b56f80778000a27
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940758462) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32117569245) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6696cdb36812d9b5696ac0048000), (unpackWindows 6 3 5 0x28fa1df47d1e03bc0038000), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940758462) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32117569245) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 2616309497
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cfedbb6750f3fe5ed9d4fcff97b675000380099bc000000006014538000180d14e0000603f3f80039d4
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25e54f3d00002810000000ca04003b6ed9dc3cfe3be6753f3f8ef99d4000f97b6773f350000281
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4346430282196) c578tlll c578tllr
noncomputable def c578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cf597b6b77f3d0ef9abdfcf4000eb767f98ef1ea99e8a000ee7400065edb9d0000dbb6e74f3d0ef9abd
noncomputable def c578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e6dbb6ff4079e5edbfd9fe797b6ff40798ef97f53cf4dbb6b77f3d36edadd01e63bc7ba67f98ef97f5
noncomputable def c578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4345808476893) c578tlrl c578tlrr
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2654960892829) c578tll c578tlr
noncomputable def c578trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cf401de258002800048efcd401de2580003db73829a8a0000e0a7a28000382000004bce080005db7382
noncomputable def c578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf76ddb38f3fbdb76cefcfef6ddb3bf3fdf2f6cefcfa01df318003df2f6ce3cff7cbdb38003bdb76ce
noncomputable def c578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047569857734) c578trll c578trlr
noncomputable def c578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9fe77cd7faa7f9ddb5fea01e77cd7faa7f9bdb5feafcff76ddb3a7f98075fea01e6f6d7fa8079ddb5fea
noncomputable def c578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9fe601df59c079ddb7d379fe776df4dc079bdb7d3701e6000349c079df2fd379fe77cbf4de7f9bdb7d37
noncomputable def c578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747034240271) c578trrl c578trrr
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047936071374) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747091835901) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77cddb77b6e01def97b6edcbda00240018000), (unpackWindows 10 3 5 0x3f3f9e7f3cf53fcc079fe6a000f3d166a28000), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4346430282196) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrl.values = true := by
  decide +kernel
theorem c578tlrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrr.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4345808476893) c578tlrl c578tlrr (by decide +kernel) c578tlrl_closed c578tlrr_closed
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2654960892829) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trll.values = true := by
  decide +kernel
theorem c578trlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trlr.values = true := by
  decide +kernel
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047569857734) c578trll c578trlr (by decide +kernel) c578trll_closed c578trlr_closed
theorem c578trrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrl.values = true := by
  decide +kernel
theorem c578trrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrr.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747034240271) c578trrl c578trrr (by decide +kernel) c578trrl_closed c578trrr_closed
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047936071374) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747091835901) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 3896309497
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c3ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 9016309497
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f4f3d03f40f100c0cfc3ff03f1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 10296309497
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403033f00fd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 14136309497
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1a8eed8dc000edbb6330f1a80038dcac6a000e37000380098bc00000000602b1580001803c6a00006000038eed8cc
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2000ef5400036ed99d8d62000eeb400000097953c6adbb6372b1ab6ed8dc0000000ca040000eed99d
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962066692316) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1a80776c6000a000123800380776c63c6a01ddb18000012f3828d623bb6f54078b6edbd58d62dbb6f540005db3382
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d6376deade3588077ab701e376deadc0788000aa73c6b76ddb1ab1addb76c68d62000163c0788077ab7
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037792966) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32362126293) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dc03bb6ed1dda00240018000), (unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962066692316) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037792966) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32362126293) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 15416309497
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f7c3103c4cfc00c3c303ff03f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f83f2fff7c3230f83fe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 16696309497
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40f10fc4cfc00c3c303ff00fd
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe0fc8c3ef0f83fe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 20536309497
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8c3e03c403033f00fd
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21816309497
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f40f100c0cfc3ff03f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe0fc8c3e33f8ffe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 23096309497
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fc0fd0ff4ffc00c0cfc03c43f2
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2680789217
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3030c0c4cf1
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc0f40fdc3f7cfd
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8c3ef0f8cfecfc8ff233cbcf20fcbff2
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc03cff8ffefffbc0f
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 3320789217
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe30f8cfef3f8ff2f3c83f2cfcbff2
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef0ccccf
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 3896789217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c0f8cfd0ff4ffd0fc4ff100c00f133c40fd
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffefff8ccff3f83fef0fb0fe33fb3fe
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 5240789217
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff230fb00fcfcb0fd0fcb0f100c00f103f4ff2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 5880789217
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf30f8ff2ffc80330fc80fdc3f40f100c0c30c3c73f2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 7736789257
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c3e03c40300c300fd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7736789457
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd33c43f100c033c03c4ff1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ffbffe333fcfe30fbc3e33f83fe
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 15416789217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0fc8c3e3ffbcfd0ff7c3d00c00f103f7ffd
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 16696789217
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83fd3ff40fd00c00f10fc4cfd
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0f8cfef3f8ffe
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 18040789217
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7cf10fc40f100c303033c40fd
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefff8cfe30fbc3e0ffbc03
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 18680789217
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0fcbcfd0ff4ffd0fc40fd00c3c3003c4cfd
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 20536789357
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c80f10cf40fd0f30fcc00c00cc3330331
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f3fc8c3e3cf8f3f
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 121589257
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0c3fd03c83f203c403d00c00cc0f300fd
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 121589437
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c333f83fe3ffbffd0fc83fd33f7cfd3ff4c3e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 121589457
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40f100c00fc0ff03f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe3ff43f230f8cfe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 121589477
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 761589237
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fdfcf3000f1c03c433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcfc3f2c0fc8c3f20c0f8cff3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 761589277
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3fecff8ffec3f8cfec0f8c3ef0fbcfe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 761589437
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8c3e0ff4ffdfff4cfe
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 761589457
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330fbffd0fc8cfef3f7c3d03f4ffc00c0cfc03c43fd
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 761589477
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c0cfc3ff03f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfe30fbc3e33f83fe
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 118877257
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c70cc00c000c0330031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c3c3f4c0230fb0c3
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 119037257
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f70cc00c000c0330031
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0cc3e000b00230080c3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 119197257
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f70cc00c000c0330031
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c33008c3ec00f0c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 120477257
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0fc3203f4c3230fbc3103c40cc00c000c00c403d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 120637257
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c330cbc3230f80f100f40cc00c000c00c40fd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 118557277
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c300f8c3e03c403003300fd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 118877357
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4f310cc7331fcc703130c40cc00c300cc333c31
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0ccc2f308c0203f70fdf008c3e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 118877377
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30c08c3e03c403003300fd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 3958557457
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e0f0cc3d00c00fc03c40fd
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 5238557457
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f30f40fd00c00fc03c4c3e
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 7798557457
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033c0fd30f8f3e03c4c3d00c033003f0f3d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 11638557457
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f40fc00c00f00fc03fc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c3c3033ccfe0ff4ffd30f8ffe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 15478557457
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 16758557457
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 18038557457
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f8c3d03f4cfd03c4cf100c303003f3cf1
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00c3c330fccff
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 20598557457
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f43fc00c03f003f00f1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fccfe0ff4ffd30f8ffe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 21878557457
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccfe3ff4c3e3ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 24438557457
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 118557477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83c303c403003f00fd
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 10358557497
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e0f0c0fd00c00fc03c403e
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 23158557497
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcffe33f83fe0f0cc3e03f43fd03c403003f03fc0fc40fe
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c630M : Machine 4 := unpackMachine4 2870717217
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c330fbc3e0f0ccfd00f40fd03c4030c0c003133c4c02
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 2872317217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0cc3e030c00f33f403d03f403100c3c3003c4c32
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 4150557217
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303f403003c403e
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 15670557217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c330f403003c40fd
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 16950557217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff03f403003c4c3e
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 502717237
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff31f3cc43f31cfcc40f31c3cc4c0cc000c3000cf0330cf31
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0fc3c30c0f803c3c0f0f33c23cf0b00fdc03c400fd0cf0bf3c2
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 502717277
noncomputable def c636tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3a936c1cd005a4db0734a2e936c1cd28ba41b07340000000060005a0009734016906c1cd28ea41b0734
noncomputable def c636tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16906c1ab400041b0695000136c1a5400041a6281a3a8004dcd0000000328100009698a040000009695
noncomputable def c636tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798708143924) c636tlll c636tllr
noncomputable def c636tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16906c16e68ba00136ada3a8004dab68ea4db06ada3a906c1ab405a4db06ada2e936c1ab405a00136ad
noncomputable def c636tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123a8ba00135b9a3a8004d6e68ea4db05b9a3a906c16e405a4db05b9a2e936c16e405a00135b9
noncomputable def c636tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798776944057) c636tlrl c636tlrr
noncomputable def c636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798776944301) c636tll c636tlr
noncomputable def c636trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x751cd836908b47360da425d1cd836909745b60da42000ad836868b4700009a62d16d836909d45b60da42
noncomputable def c636trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75160002738b4580009ce5d160002739747026da425d1609b6909d45826da422d1c09b6909d47026da42
noncomputable def c636trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774573054530) c636trll c636trlr
noncomputable def c636trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1cd83614d745b60d8537516d83614c002b60d853751c0002738000012d3030000d834c0cb45b60d853
noncomputable def c636trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x751c09b614cb47026d8535d1c09b614d745826d853751cd83614c002826d8532d1609b614dd45826d853
noncomputable def c636trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599663560787) c636trrl c636trrr
noncomputable def c636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599606884814) c636trl c636trr
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672324122) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2736c20d8026d6c1a04b40048000), (unpackWindows 11 3 5 0x147528ba00b4751cba38b473a8b5d165a2c0028000), c636t⟩
theorem c636tlll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlll.values = true := by
  decide +kernel
theorem c636tllr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tllr.values = true := by
  decide +kernel
theorem c636tll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798708143924) c636tlll c636tllr (by decide +kernel) c636tlll_closed c636tllr_closed
theorem c636tlrl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlrl.values = true := by
  decide +kernel
theorem c636tlrr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlrr.values = true := by
  decide +kernel
theorem c636tlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798776944057) c636tlrl c636tlrr (by decide +kernel) c636tlrl_closed c636tlrr_closed
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798776944301) c636tll c636tlr (by decide +kernel) c636tll_closed c636tlr_closed
theorem c636trll_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trll.values = true := by
  decide +kernel
theorem c636trlr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trlr.values = true := by
  decide +kernel
theorem c636trl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774573054530) c636trll c636trlr (by decide +kernel) c636trll_closed c636trlr_closed
theorem c636trrl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trrl.values = true := by
  decide +kernel
theorem c636trrr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trrr.values = true := by
  decide +kernel
theorem c636trr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599663560787) c636trrl c636trrr (by decide +kernel) c636trrl_closed c636trrr_closed
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599606884814) c636trl c636trr (by decide +kernel) c636trl_closed c636trr_closed
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672324122) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 502717337
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330f8f3e33080f103f4fc2cf3330cc330f3000c0c30c030331
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 502717397
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf433103c70cc00c300ccc333cc
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03030cf3e3308fc230f8c03
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 502717477
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25a6281016905c1ed005a4d707b40000000ca068fa00137ac000000006028fa41707aca3e935c1eb005a00097b4
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168004d6f405a4d705bda3e935c16f405a41705bd00000025a540004170695000135c1a568fa41705bd
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68838017) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09ae909f47ae0ba422d1e09ae908b4780009a6000a0001238002812da1a000ab836868b47ae0ba42
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09ae14c002826b8532d1e09ae14cb47ae0b853000004b4c0c0002e0d303000ab82e14df47ae0b853
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149496916430) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815888012733) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x139ae105c1706812d04d6b82c0048000), (unpackWindows 6 3 5 0x28fa00b47d1e5a3c0028000), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68838017) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149496916430) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815888012733) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 502717537
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f83c333080fd0ff4fc20cc70fccff0ff000c0cf0c0f00f1
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 502717577
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0c0fd3308fc2cff033100c303cc3f00f1
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 502717597
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c70fc00c303cccf33fc
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 502877217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f703d00c033103c433d
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8183037217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f080fd33f4ffd03c4cf100c03300cc4ff1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3fcfecffbffe3cfbf3e30fbc3eccfb0fe
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 20983037217
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff4cc203f4cfd0ff4cf10fc433100c03f003c4ff1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30fff3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8183197217
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0f0cc3e3cfb00f33080f103f4f3000c0c300cc4fc2
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 20983197217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0f0cfc230fb03f0ff40f103f4ff000c0cf00cc4cc2
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 504317337
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc3e3cf8cf203c40fd3fcbfccfc33cccf0300300030c0c3c30331
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 504317377
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0cff203f4cf230fbfcc0cc7f0c00c3c0cf3300f1
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 504317537
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8cfe3ff8cf20fc40fd0ff4ff2
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 504317577
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c330f8cf23fc8cfe03f433103c7cfc00c3c3cfff03fd
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 8184637217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8cfd3ff40f100c03300cc40fd
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 20984637217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c03f00cc43f1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 566877217
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3e33f8ffe03f43fd00c00f10fc4302
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 8248477217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40fd33f4cf100c033003c4ff1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 21048477217
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc40fd33f4cf100c03f003c43f1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe0cc8c3ef0fbcfe
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 8248637217
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8ffd0cc80fd00c033003c4cfd
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21048637217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd3ff43f100c03f003c40fd
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 758557237
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3c3f4c3ecfcc0f1c3c4ccc00c300cf3300fd
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 758877257
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf33008c3e33cc3f3
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 759037257
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdf33303100c3c0c33300f1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c008c0230fbcf3
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 759197257
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33008c3ec0cfcf3
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 759517257
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f030ccc00c000cc033ccc
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff330f8cf303f70fd300bcf3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 759677257
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f40f1c3c403d3333ccc00c0c0cf033031
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf33008c3e03cfcf3
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 760477257
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703df33303100c3c0c3333c31
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cbc3230fbcf3
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 760637257
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf330cbc3230fbcf3
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 761117257
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc0c40f1c3c70cc3333c0c00c0c0c0333ccc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3c3f4c3230f8cf3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 761277257
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f7ccc00c3c0c3333031
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf330c8c3e33cc3f3
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 2038557277
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3cc3e00fb03ef0f8cf103f4ccc00c00cc03c4cfd
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 3318557277
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 4598557277
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff703e03f4cfd0ff4cf10fc4fcc00c0ccc03c4ff1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 5878557277
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00ccc3ef0f83f333f4cf103f4ccc00c0c3003c703e
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8438557277
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdc0f8ff103f4cfd3f300f100c03303330cf1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3fefff83f3fcfb0fef0fb33e3cfbcfe
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 12278557277
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4cf13fc40fd3330fcc00c0cf03fc00f1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0ccc3f3c3fbcfec0f8c3ef0fb3fe
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 14838557277
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 16118557277
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 17398557277
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03c4cf100c0ccc3f30ff1
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffefff83f333fbcfe30fbc3ec3fb3fe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 18678557277
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f80fd33f7cfd03c4cf100c3c303333cf1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0fbc330fcccff
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 21238557277
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff43f13fc40fd3f300f100c03f03330cf1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 22518557277
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffefff83f333fbcfe30fbc3ec3fb3fe
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 25078557277
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3fc40fd33f40f100c0ccc3f30cf1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3ec3fb3fe
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 3318557397
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30f83f303c403033300fd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 16118557397
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcc3ef0f83f333c40fd00c0ccc03c4cfd
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 10998557437
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c430fc0f3f000f1fffc0f03c000c3f030fcfc0ff3c
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0fcf803f30cf3c303e3c3f40cfd3fff40f3e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 2) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 2) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 23798557437
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d6e01b7b12b7eb62fab4bf6a36c6ef2fdabdb1bbcbf6a000123007a8000bac00000000603b5480001803d6e0000602b7e8003ab4
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb99501eaf6c6f9000000032810000d8eca04003b639acc3d6f17b7b13b5bc5edec4000e002eb3007a8db1be4
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4079011421892) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bdb1cee000036c76780003db1d9e000a36c73bafdab62f6ddbf6a000da9407a80036dd01ead8bdb74002800058e
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7ec5ed8d7000e01b635eb7e806d8d7000f17b635c0000173383ed6e36c5fd8f5bbdb17f6ed6ef6c5fd80004733383
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055368353782) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56859029) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36397b6236c5b17c5ed00da002c0018000), (unpackWindows 7 3 5 0x15bf7b5b9eb7bf6a03d40038000), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4079011421892) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055368353782) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56859029) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 4598557457
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40fd33f43fd3fc4cf10fc4ffc00c0cfc03c7c3d
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf0fccffefff8ccf0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 5878557457
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333cff300cc3f3cfcfff3
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8438557457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd3fc7c3dfcf4ffc03c433c00c033033f0cf1
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcffff83f3333cf3efcf8c3e3ff7ffdf0fbcfe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 9718557457
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf400fd3ffc4f03d00cf400f13c3c43f3c000c0333c0c3f0f3f1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf033cc03f30c33ff0fefcff8303e3cff4fffdfc0fbfffe
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 2) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 10998557457
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333cc3e0cf8f3ef0f7f3d00c0cfc03c40fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 12278557457
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf00ccc3e3cf83f3fcf40f1f0f4f3000c0c3033f00fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16118557457
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc3d00c0cfc03c40fd
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 17398557457
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c7c3d00c0cfc3ff00fd
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 18678557457
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f40f100c3c3033f3c3d
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 21238557457
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f1f0f40fd0ff0ffc00c03f033f00f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff30f8cfe0ff4ffdfff4ffe
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 22518557457
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3e0ff7ffd0fcfc3d03f4ffc00c0cfc03c7cfd
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 23798557457
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d03f40f100c0cfc3ff03f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fefff4c3e33f8ffe
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 25078557457
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f3fff4c3e33ffc3d03f4ffc00c0cfc03c7cfd
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 2038557477
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3ef0f83f303c40fd00c00fc33f0cfd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 3318557477
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 4598557477
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c0cfc3ff03f1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ffbffe0fcfcfef0f80fe33f83fe
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 5878557477
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f3f0f8033003c0fd33f4cfc00c0c3003c4c3e
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8438557477
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0fcff3ef0f8f3ef3f8ffd03f4cfd3ff00300cc0cfc03c4c3e
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 12278557477
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f4cfc00c0cf03fc0ffc
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fcfcfe3ff4c3ef0fbffe
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 14838557477
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 16118557477
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 17398557477
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff8ffd33f43fd03c403033f0ffc03f4c3e
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18678557477
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3033f00fd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 21238557477
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc40fd33f4ffc00c03f033f00f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 22518557477
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f40f100c0cfc3ff03f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 25078557477
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fffcfe30fbc3efff80fd33f4ffc00c0cfc03c4ffd
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 10998557497
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f83f303c403033f00fd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 23798557497
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f333f8ffef0fc0fd0ff4ffc00c0cfc03c4c3e
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 2102557277
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00f8c3e0fcc0fd00c00cc03c4cfd
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 2102557297
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f83f3003c0fd00c00cc03c4cfd
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 2102557397
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3cc3ef0f833333c40fd00c00cc03c4cfd
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 2102557477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e0fcc0fd00c00fc03c4cfd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 2102557497
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c3cf30fbc3e0fcccf103f40fc00c303003c4cfd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 5942717217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0230f8cfd03f70fdf3f70f133c4c3100c303003c7cf1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 5944317217
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230fb0fd33f7cfd03c70f100c3c3030c40fd
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 12342557217
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cffffbc3ef3f83333ff40fd33f4cf100c00f13fc4c3e
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 14902557277
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fff03e30fbc3e33c40fd00c0ccc03c4cfd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 14902557297
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf3300f100c0c3033330f1
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffff30fcf3f33fcf03f
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 14902557477
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0fd00c0cfc03c4cfd
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 14902557497
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e0fcc3ff33f40f103f4cfc00c3c30f3f3cfd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18742717217
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080fd33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0fbc330fcccff
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18744317217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c30f0c40fd
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 3510717217
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3008c3e33f40fdc3f7cfdf3c70f133c703100c303003c703d
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 3512317217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c3ec3f4cfdf3f70f1c0f703100c3c3003c40fd
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3fff3f03f3f3f3cc3f33fccccf
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 4790557217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0ff4ffdc0f8ff103f4cf100c00f10fc4cfd
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fffe0fccccf0ffb3fec3f8cfef3f8ffe
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 8630557257
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f83f303c40300c300fd
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8630557457
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3fc40fd33f40f100c03300cf0cf1
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3fcfef0f8f3efcfbffe
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16310557217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f3f0f403003c40fd
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 17590557217
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e3ff4c3e33f403003c40fd0ff4cfe
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1206717257
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fd0f08c3e03c403d00c00cc0f300fd
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 1206717477
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 1208317237
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fdfcf3000f1c03c433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f30c0f803f3c0fcf3ff23ffcbcff2c3fc8cff20ffcbfff2
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 1208317257
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f40f100c0ccc3f303f1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fc8c3e33f8ffe
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
