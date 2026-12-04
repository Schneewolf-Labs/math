import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c3062M : Machine 4 := unpackMachine4 25083847467
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe0fcbc3e33f80310000cfc3ff00f2
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f3ffbffe0fcc0ff
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 25087047467
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccfff3f80f2f0f8ffc0000cfc00c7ffe
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 25026247487
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc0f20fccffc0000cfc00c7c3f
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 25090255227
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2ff340f2f3370313334fcdcf330cc0f3300c000000c0330031
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3f3c83f33fcc0ff
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 25090255247
noncomputable def c3066tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cccf300cc000000cc0330cc
noncomputable def c3066tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff37ccd00340cd33343cd
noncomputable def c3066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c3066tll c3066tlr
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0fffc3fffccc3fcfcccf2f3c83f33fcc0ff
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066tll_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tll.values = true := by
  decide +kernel
theorem c3066tlr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tlr.values = true := by
  decide +kernel
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c3066tll c3066tlr (by decide +kernel) c3066tll_closed c3066tlr_closed
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 25090255327
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3f00c400d0000c00c030ccd
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 25090255527
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fccccd03c8c3f0cc733c00c4cc000000c0c0f030d
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 25090255567
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23334fcd03cb3fc000303cc3f0031
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 25141471207
noncomputable def c3070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff03e0fccc3f0c34ccd0000cc000c40f2
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3070t⟩
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  decide +kernel
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 25109479207
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4d70eb4500120137534000570eb2500000008a04000570e28100125c3ad1409880b876802635ae1da000056b87580000000040000496b875800135ae1d623a58000281
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x98d70ed7500000114e0a3a5d6b5ae105975ad6b85365d6b5ae10262000b5d416596b5ae14d965ad6b8536580b5ae14d960016b8416580b5ae18e9602d6b863a596b5ae1
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1310514509) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38002697000f5c39a5c00039b34834c755ad70b800009b34834c74000162d31d16b5c2e002d5ad70b800b16b5c2e4c7400170b809b00b5c2e026c5ad70b809b56b5c2e
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1201763ac004e1dd8eb002d5ae16ec09b56b85bb4c755ae16ec00b16b85bb026c5ae16ec09d570eeb70001873667c09d0002eb7026c02e16ed31d16b85bb
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 317855) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102519682) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad705ae005c56b52d6a02d6b8761cd009a00140010000), (unpackWindows 6 3 5 0x131d0136002c04c40048000), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1310514509) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 317855) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102519682) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 25141479207
noncomputable def c3072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c370f0dcc0c4f00dfc037f3c0000c733c00000033c03cf030031
noncomputable def c3072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03cb30cd3c337f0cd3fc37ff0df3c343f0dcfc3430cd
noncomputable def c3072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c3072tll c3072tlr
noncomputable def c3072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcfc3f3fc3cc03f3c0fcc30f3cc3cfc0fef03c8c0fef00ccf0f3
noncomputable def c3072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03ff303f003ff00ff300ffc03fccfccf3f3fcfcc303f
noncomputable def c3072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c3072trl c3072trr
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3072t⟩
theorem c3072tll_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tll.values = true := by
  decide +kernel
theorem c3072tlr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tlr.values = true := by
  decide +kernel
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c3072tll c3072tlr (by decide +kernel) c3072tll_closed c3072tlr_closed
theorem c3072trl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trl.values = true := by
  decide +kernel
theorem c3072trr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072trr.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c3072trl c3072trr (by decide +kernel) c3072trl_closed c3072trr_closed
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 25090295267
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fcccd000030c00c40f2
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 25090295467
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc80f233c8ccd000033c00c4fcd
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 25090335327
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20fccc3ff030031000000c3030cfd
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 25090335527
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0f20cc4cfd3ff43f3
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 25090359207
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc0f20fcccfd00000313ff7c3f
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 25090375427
noncomputable def c3078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f330fccfd30f7c3d03c83fc33f3cfcf0f0000f000c3c03f0031
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3078t⟩
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  decide +kernel
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 25157447247
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c338c0f2f03c830ce000c7003100000c00cf003000f2
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc0fc00ff303fff3f300fcc33f33cfcc303f
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 25157447447
noncomputable def c3080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40031c00c4c03c00000003cc00f3c03c
noncomputable def c3080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033b00ce3033bc0f2003cb00f2303c800ce
noncomputable def c3080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c3080tll c3080tlr
noncomputable def c3080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc3f3f0fcc03f3cc338f0cefc33b03f3
noncomputable def c3080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ff00ff303ff303f3cfcff3f30c0fc00ff
noncomputable def c3080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c3080trl c3080trr
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3080t⟩
theorem c3080tll_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tll.values = true := by
  decide +kernel
theorem c3080tlr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tlr.values = true := by
  decide +kernel
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c3080tll c3080tlr (by decide +kernel) c3080tll_closed c3080tlr_closed
theorem c3080trl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trl.values = true := by
  decide +kernel
theorem c3080trr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080trr.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c3080trl c3080trr (by decide +kernel) c3080trl_closed c3080trr_closed
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 25160695207
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccce0fccc3f003700d0000c0000c40f2
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 25160735207
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c33803f30c0fcc03d000033000000c400f2
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 25160775207
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fcc0f23338c3f0cf4331c0f4cc000000c000c733d
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 25173447367
noncomputable def c3084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c00c7c0c000000c303030c
noncomputable def c3084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce303bc0efc3bff2fcc80f2f3c800e
noncomputable def c3084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3084tll c3084tlr
noncomputable def c3084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccfcf30fcfc333f3bfce30ccf33
noncomputable def c3084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c3084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3084trl c3084trr
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084tll_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tll.values = true := by
  decide +kernel
theorem c3084tlr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tlr.values = true := by
  decide +kernel
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3084tll c3084tlr (by decide +kernel) c3084tll_closed c3084tlr_closed
theorem c3084trl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trl.values = true := by
  decide +kernel
theorem c3084trr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trr.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3084trl c3084trr (by decide +kernel) c3084trl_closed c3084trr_closed
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 25189447227
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff3f80fe33f83f3f0c403130c4c0c0003000f0300f2
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 25189447267
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fff0330c3fb303300fccf032fc0c8003100000f00cf00c800f2
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 25189447287
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f003fff033f00ccf03300fcff032003c8003100000f00ccc0c830fe
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 25189447327
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0fccc3ff030031000000c30300f2
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 25189447387
noncomputable def c3089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20003c0c00c4cfe
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3089t⟩
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  decide +kernel
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 25189447447
noncomputable def c3090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfe0fccc3ff0c40f20003c3c00c4cfe
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3090t⟩
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  decide +kernel
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 25189447467
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3ff0c80f20003c3c00c4cfe
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 25189447487
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc330fccc3ff0c80f20003c3c00c4cfe
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 25189447527
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcffe0cc40f233f83f3
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 25189447567
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc0f20003c3c00c4cfe
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 25189447587
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff33f803103cbcfc0003c3cfff0ffe
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 25192655207
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0fff3f80fe33f83f3f037c313034031000300030c40f2
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 25192735207
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0fccc3f30f7c3d0003c0000c40f2
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 25205447367
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf83310cc80f20f30fcc00000c03330031
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff330fcf3ffff8cf333fbcfe3ff83f3
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
