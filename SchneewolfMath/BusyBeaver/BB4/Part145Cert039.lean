import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c3073M : Machine 4 := unpackMachine4 25410292477
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2300c8c0f2033340cf1303340fcd0fc30300c0cc303330000c0033003cc000f1
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f333fcb30330ffccc0ff
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 1093508477
noncomputable def c3074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0330ccc0f3000c00c00f00fc0c0c
noncomputable def c3074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdc3c43f1cfc70cd
noncomputable def c3074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3074tll c3074tlr
noncomputable def c3074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3b00e0c38f32c0c8332ccc800e
noncomputable def c3074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3383cecf38cf3
noncomputable def c3074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3074trl c3074trr
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3074t⟩
theorem c3074tll_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tll.values = true := by
  decide +kernel
theorem c3074tlr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tlr.values = true := by
  decide +kernel
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3074tll c3074tlr (by decide +kernel) c3074tll_closed c3074tlr_closed
theorem c3074trl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trl.values = true := by
  decide +kernel
theorem c3074trr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074trr.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3074trl c3074trr (by decide +kernel) c3074trl_closed c3074trr_closed
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 1096708477
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd03343f100370cd03c4fcc00c4c0c00c0c3033330f1
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3ce30cfcf3cc3b00e0c3b332c0c83323ccb0ce
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 1109508477
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc320cf34cfcd0ff3400f130334300c000c00c300f030cccd
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff33f3cf33f33cfcf3c33cfccc0f0e33cc83f32cc0ccf0f3
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 1119108477
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c8333233f343fcd300c8c0cd333343c0c000c0300c003c433cd
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffccfff33f3cf33f33cfcf3c33cfccf30330fcc80f0e030ccf0f3
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 1128708477
noncomputable def c3078tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f033ccc00c3c303033fcc
noncomputable def c3078tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cd3fc7ff130370cd
noncomputable def c3078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3078tll c3078tlr
noncomputable def c3078trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33efcc803ec0fb332ff370320cc8f32
noncomputable def c3078trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c3078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3078trl c3078trr
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3078t⟩
theorem c3078tll_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tll.values = true := by
  decide +kernel
theorem c3078tlr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tlr.values = true := by
  decide +kernel
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3078tll c3078tlr (by decide +kernel) c3078tll_closed c3078tlr_closed
theorem c3078trl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078trl.values = true := by
  decide +kernel
theorem c3078trr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078trr.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3078trl c3078trr (by decide +kernel) c3078trl_closed c3078trr_closed
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 1141508477
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cd003c403f130334300c0c3300cf0000c030f00f3c03ccc
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcf30333c3ccfcf3300f80f3e300c8333203cc8cf3e
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 1151108477
noncomputable def c3080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8333200f3433cd03f3400f100fc430cc000c0300c0f330c0cd
noncomputable def c3080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0cf30f3ccfcf3cc0cc30f3300f80f3e33cf8f0f3
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3080t⟩
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  decide +kernel
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 3650316477
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1cc030330c000c330300c033330c
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3c03330cccf3333303c8ccf203334cccd300cb3033
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 4930316477
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd0333400f1000c0300c0cc300cf1
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f3333cc03c0333303c8ccf2cc0cc3333
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 8770316477
noncomputable def c3083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c3c30c0cf03030cf0c000c00c303030c300c
noncomputable def c3083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c40cd03c70f133c70cd
noncomputable def c3083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3083tll c3083tlr
noncomputable def c3083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3f230cc33303cb0f2c0c8332ccc83f2
noncomputable def c3083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf0ffc3cccf303c30ffccccf33fcf30f
noncomputable def c3083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3083trl c3083trr
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3083t⟩
theorem c3083tll_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tll.values = true := by
  decide +kernel
theorem c3083tlr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tlr.values = true := by
  decide +kernel
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3083tll c3083tlr (by decide +kernel) c3083tll_closed c3083tlr_closed
theorem c3083trl_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083trl.values = true := by
  decide +kernel
theorem c3083trr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083trr.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3083trl c3083trr (by decide +kernel) c3083trl_closed c3083trr_closed
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 10050316477
noncomputable def c3084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc31f0c40313c33f0cc0c7f303033c3000c0c303cc3c0c
noncomputable def c3084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd0c3730d033700d3037cf1c3c4cf10037c0d
noncomputable def c3084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3084tll c3084tlr
noncomputable def c3084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccfc33c0ccc330ccf0f2cfcb0320f373cdccc8033
noncomputable def c3084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcc3cf0ffc3cc0ff03c00f33ccff3c03c30f
noncomputable def c3084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3084trl c3084trr
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3084t⟩
theorem c3084tll_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tll.values = true := by
  decide +kernel
theorem c3084tlr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tlr.values = true := by
  decide +kernel
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3084tll c3084tlr (by decide +kernel) c3084tll_closed c3084tlr_closed
theorem c3084trl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trl.values = true := by
  decide +kernel
theorem c3084trr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084trr.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3084trl c3084trr (by decide +kernel) c3084trl_closed c3084trr_closed
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 12610316477
noncomputable def c3085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4f0c00c0c0cf033f0c
noncomputable def c3085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cb332c3c83cdc334ccdf3373cd
noncomputable def c3085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3085tll c3085tlr
noncomputable def c3085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ccff3333cc333c0ccc33f0cf333
noncomputable def c3085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3c3ff0f333c30fc03cc0ff03f30f
noncomputable def c3085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3085trl c3085trr
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3085t⟩
theorem c3085tll_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tll.values = true := by
  decide +kernel
theorem c3085tlr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tlr.values = true := by
  decide +kernel
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3085tll c3085tlr (by decide +kernel) c3085tll_closed c3085tlr_closed
theorem c3085trl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085trl.values = true := by
  decide +kernel
theorem c3085trr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085trr.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3085trl c3085trr (by decide +kernel) c3085trl_closed c3085trr_closed
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 15170316477
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550009a1d00009a35c54000478d7150000000ca04b8bc6318f0c4f718c63c000035c92812e2e98c63c313d80098d02e2e04c63c0002d1aec2400000000600002800050c000bc6bb09313da6318f0
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c63c6e3017098f2f3c05c463cbcf2e2604d36dc00071ae483000a04d1aacb89c63cdb72a8e000120c05c268d9ba01711e366e8b89c631e6d017118c7974b898131e6d01540000e0800051ae483
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24736112221) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118f009a46314c6204c78d751ae8f1a9a340048000), (unpackWindows 5 3 5 0xb82e2602a80028000), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 2) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24736112221) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 16450316477
noncomputable def c3087tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1fcc30f031003c7f00c0cc30300c000c3f0303c030f30c
noncomputable def c3087tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccdf0334f0cdfc334fcf1ff3c43cf1fc3c40cf1cf3c4c0cd
noncomputable def c3087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c3087tll c3087tlr
noncomputable def c3087trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0cc0333f03c8ccf2f33c8c032f00c8fccd0f3373ccdff334c0f2
noncomputable def c3087trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcccccf333fccccc33f
noncomputable def c3087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c3087trl c3087trr
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3087t⟩
theorem c3087tll_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tll.values = true := by
  decide +kernel
theorem c3087tlr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tlr.values = true := by
  decide +kernel
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c3087tll c3087tlr (by decide +kernel) c3087tll_closed c3087tlr_closed
theorem c3087trl_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087trl.values = true := by
  decide +kernel
theorem c3087trr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087trr.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c3087trl c3087trr (by decide +kernel) c3087trl_closed c3087trr_closed
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 17730316477
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f2fc0c8c0f2300c80ccd33334f0323c3340cf130334330c000c0300c003c7f0cd
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f0ccff303ffc0ff333f0cccff03300ccffcf2333c8fcf2cc0cf3333
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 19010316477
noncomputable def c3089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf13c33f0c00c0c0cf0300f1
noncomputable def c3089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2ff37032cccb3cd3337ccd0f34fcd
noncomputable def c3089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3089tll c3089tlr
noncomputable def c3089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ccccf3330cfc330ccff33
noncomputable def c3089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3ff0fc33fccfff3f
noncomputable def c3089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3089trl c3089trr
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089tll_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tll.values = true := by
  decide +kernel
theorem c3089tlr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tlr.values = true := by
  decide +kernel
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3089tll c3089tlr (by decide +kernel) c3089tll_closed c3089tlr_closed
theorem c3089trl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089trl.values = true := by
  decide +kernel
theorem c3089trr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089trr.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3089trl c3089trr (by decide +kernel) c3089trl_closed c3089trr_closed
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 22850316477
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c83cdcf34ccd03370cdf334cf103c70f13c300303033c0cfc33cf1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffff3f33ff33f30fc33f3cfccf33ccff330ccf0f2cfc8c33ccccff3
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 25410316477
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303330fc8cff2303c80fcd300c8ccf23033400f1033c4330c000c0300c0fc300ccd
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fffccffccfffcf3ff30ff333fcc3ffcfcff303fcccfc33f30cccc0f330ffccc0ff
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 1141548477
noncomputable def c3092tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c3092tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f10f333ccc330cccf330fcc
noncomputable def c3092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3092tll c3092tlr
noncomputable def c3092trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8ffdfff7032c3f43fd3fc7ff103f73fd
noncomputable def c3092trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c3092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3092trl c3092trr
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3092t⟩
theorem c3092tll_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tll.values = true := by
  decide +kernel
theorem c3092tlr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tlr.values = true := by
  decide +kernel
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3092tll c3092tlr (by decide +kernel) c3092tll_closed c3092tlr_closed
theorem c3092trl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092trl.values = true := by
  decide +kernel
theorem c3092trr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092trr.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3092trl c3092trr (by decide +kernel) c3092trl_closed c3092trr_closed
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 1093572477
noncomputable def c3093tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000c3030ff000c03f0cfc3ff0
noncomputable def c3093tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4fccf3303cccf33fcc
noncomputable def c3093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3093tll c3093tlr
noncomputable def c3093trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c3093trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cec0c800ec03b0ce
noncomputable def c3093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3093trl c3093trr
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3093t⟩
theorem c3093tll_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tll.values = true := by
  decide +kernel
theorem c3093tlr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tlr.values = true := by
  decide +kernel
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3093tll c3093tlr (by decide +kernel) c3093tll_closed c3093tlr_closed
theorem c3093trl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093trl.values = true := by
  decide +kernel
theorem c3093trr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093trr.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3093trl c3093trr (by decide +kernel) c3093trl_closed c3093trr_closed
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 1096772477
noncomputable def c3094tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3094tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c3094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3094tll c3094tlr
noncomputable def c3094trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c3094trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cefff7032c03b0ce
noncomputable def c3094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3094trl c3094trr
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3094t⟩
theorem c3094tll_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tll.values = true := by
  decide +kernel
theorem c3094tlr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tlr.values = true := by
  decide +kernel
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3094tll c3094tlr (by decide +kernel) c3094tll_closed c3094tlr_closed
theorem c3094trl_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094trl.values = true := by
  decide +kernel
theorem c3094trr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094trr.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3094trl c3094trr (by decide +kernel) c3094trl_closed c3094trr_closed
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 1099972477
noncomputable def c3095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc7fcccf30fcc03c7ccc3030ccc3fc00300fc33f0ffc03cc
noncomputable def c3095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3cecf380ce003b00ec3380323ff7ffd0ff7ff103f70fdcff7032
noncomputable def c3095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3095tl c3095tr
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3095t⟩
theorem c3095tl_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tl.values = true := by
  decide +kernel
theorem c3095tr_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095tr.values = true := by
  decide +kernel
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3095tl c3095tr (by decide +kernel) c3095tl_closed c3095tr_closed
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 1109572477
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4300c0cf303fcc00fc033f0000c033300fcc00ff0
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303333338c3ce33f38c032303f40cfd03ff4c0ce
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 1112772477
noncomputable def c3097tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c3097tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31ff30c310f333cc3f33c31
noncomputable def c3097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3097tll c3097tlr
noncomputable def c3097trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd3fc7ff1c3c43f1cfc40fd
noncomputable def c3097trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c3097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3097trl c3097trr
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3097t⟩
theorem c3097tll_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tll.values = true := by
  decide +kernel
theorem c3097tlr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tlr.values = true := by
  decide +kernel
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3097tll c3097tlr (by decide +kernel) c3097tll_closed c3097tlr_closed
theorem c3097trl_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097trl.values = true := by
  decide +kernel
theorem c3097trr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097trr.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3097trl c3097trr (by decide +kernel) c3097trl_closed c3097trr_closed
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 1115972477
noncomputable def c3098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f30cccf3303cc3fc3ff000c03f0cfc0c0c
noncomputable def c3098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c3098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3098tll c3098tlr
noncomputable def c3098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c0c8c32cff4ffdfff7c32
noncomputable def c3098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cf38c33033b0ce0f3bc33
noncomputable def c3098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c3098trl c3098trr
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098tll_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tll.values = true := by
  decide +kernel
theorem c3098tlr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tlr.values = true := by
  decide +kernel
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3098tll c3098tlr (by decide +kernel) c3098tll_closed c3098tlr_closed
theorem c3098trl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098trl.values = true := by
  decide +kernel
theorem c3098trr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098trr.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c3098trl c3098trr (by decide +kernel) c3098trl_closed c3098trr_closed
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 1119172477
noncomputable def c3099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f43fcc003c40ff103fc0300c000c003f00cfc033cc
noncomputable def c3099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3333f3b30330ccccccce03ff4c03230338c3ce
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3099t⟩
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tl.values = true := by
  decide +kernel
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tr.values = true := by
  decide +kernel
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 1125572477
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30cccffc0c0ccfc003030c03f03fc3ccc
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3ff43fdcff40fd3fc7ff1c3f7ffd
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 1128772477
noncomputable def c3101tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccffc0c0c03333f000c3c300fc0ff0
noncomputable def c3101tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4fccf3303cccf33fcc
noncomputable def c3101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3101tll c3101tlr
noncomputable def c3101trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff130f70fd
noncomputable def c3101trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3f83fecffb03efff703200f80fe
noncomputable def c3101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3101trl c3101trr
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3101t⟩
theorem c3101tll_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tll.values = true := by
  decide +kernel
theorem c3101tlr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tlr.values = true := by
  decide +kernel
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3101tll c3101tlr (by decide +kernel) c3101tll_closed c3101tlr_closed
theorem c3101trl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101trl.values = true := by
  decide +kernel
theorem c3101trr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101trr.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3101trl c3101trr (by decide +kernel) c3101trl_closed c3101trr_closed
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 1131972477
noncomputable def c3102tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303cc3fc3ff000c03f0cfc0c0c
noncomputable def c3102tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ff103f70fd0fc73f1ff300f1c3c4ff1
noncomputable def c3102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3102tll c3102tlr
noncomputable def c3102trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc32c0f8c3efff70320ff73fd3ff4c32
noncomputable def c3102trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c3102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3102trl c3102trr
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3102t⟩
theorem c3102tll_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tll.values = true := by
  decide +kernel
theorem c3102tlr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tlr.values = true := by
  decide +kernel
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3102tll c3102tlr (by decide +kernel) c3102tll_closed c3102tlr_closed
theorem c3102trl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102trl.values = true := by
  decide +kernel
theorem c3102trr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102trr.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3102trl c3102trr (by decide +kernel) c3102trl_closed c3102trr_closed
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 1141572477
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7fcc03c73ccf3303cc3f30c0c3fc3ff00fc003033c3cf0cfc0ccc
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 1144772477
noncomputable def c3104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0cf030ff000c03f0cfc3ff0
noncomputable def c3104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7fcc0f333cc3f300f1
noncomputable def c3104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3104tll c3104tlr
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3104t⟩
theorem c3104tll_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tll.values = true := by
  decide +kernel
theorem c3104tlr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tlr.values = true := by
  decide +kernel
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3104tll c3104tlr (by decide +kernel) c3104tll_closed c3104tlr_closed
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 1151172477
noncomputable def c3105tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030cccf330ff000c03f0cfc3ff0
noncomputable def c3105tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f13f33fcc03c43f1
noncomputable def c3105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c3105tll c3105tlr
noncomputable def c3105trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e03f8ffdc3f43fdcff7ffd
noncomputable def c3105trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3cff8c3333cc3f3
noncomputable def c3105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3105trl c3105trr
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3105t⟩
theorem c3105tll_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tll.values = true := by
  decide +kernel
theorem c3105tlr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tlr.values = true := by
  decide +kernel
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c3105tll c3105tlr (by decide +kernel) c3105tll_closed c3105tlr_closed
theorem c3105trl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trl.values = true := by
  decide +kernel
theorem c3105trr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105trr.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3105trl c3105trr (by decide +kernel) c3105trl_closed c3105trr_closed
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 1093580477
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb00e03f4ff1ffc70fd0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 1096780477
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4ccc00c0c303033ccc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0380fdcfc4ff1ffc70fd
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 1099980477
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c03b0fdffc40fd00cb3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 1103180477
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf00e00cf0fdffc40fdc0cb3f1c3c43f1f3300303030ccc03c4ff1
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 1109580477
noncomputable def c3110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc3c330f3300c0303c0c0f0c0fc30000c030303c0c03330
noncomputable def c3110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd0c3f40ff10ffc400fd003c403f13f33033cc3cf3033f1
noncomputable def c3110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c3110tll c3110tlr
noncomputable def c3110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef3038c3323003bc00e30ff4c032333f43cfd00ff4cc32
noncomputable def c3110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf3c33ccccf30f33333bcccef0c38c0cef033b3033
noncomputable def c3110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c3110trl c3110trr
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c3110t⟩
theorem c3110tll_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tll.values = true := by
  decide +kernel
theorem c3110tlr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tlr.values = true := by
  decide +kernel
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c3110tll c3110tlr (by decide +kernel) c3110tll_closed c3110tlr_closed
theorem c3110trl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trl.values = true := by
  decide +kernel
theorem c3110trr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110trr.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c3110trl c3110trr (by decide +kernel) c3110trl_closed c3110trr_closed
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 1112780477
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4f3130c7c31fcc4fcc3333cccffc0030f0c3cf03033fcc
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c33b3cec0c8ffdfff700e0ff4cfdf3f40fd3fc7ff1c3f73fd
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 1115980477
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f7ff1cfc4ff103f70f1ff300f1f3300303030ccc3f303f1
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f0cfcf3cf3b00ec338c333cc8c32f0cbffdcff4ffdc0cbf32
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 1119180477
noncomputable def c3113tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc4fccc0cf30f3cc0c330f0cc000c0300c0f0303ccc
noncomputable def c3113tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd300c8ccfd0f3f403fd303f430fd03fc43ff1003f40cfd
noncomputable def c3113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3113tll c3113tlr
noncomputable def c3113trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccef333bc30e3033bc0ce3303bcc0e30cc8c00ef0038c30e
noncomputable def c3113trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cf33333cccf30f3cf0ccfc33cc0ccf0330f0cc3333
noncomputable def c3113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c3113trl c3113trr
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c3113t⟩
theorem c3113tll_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tll.values = true := by
  decide +kernel
theorem c3113tlr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tlr.values = true := by
  decide +kernel
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3113tll c3113tlr (by decide +kernel) c3113tll_closed c3113tlr_closed
theorem c3113trl_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113trl.values = true := by
  decide +kernel
theorem c3113trr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113trr.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c3113trl c3113trr (by decide +kernel) c3113trl_closed c3113trr_closed
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 1125580477
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf032c0f80fd3fc7ff1c3f43f103c70f1333003030c0c0cf3333f1
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 1128780477
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 1131980477
noncomputable def c3116tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c0c0c3330fcc
noncomputable def c3116tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c3116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3116tll c3116tlr
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ffbc3ec0f8c3e30c8ffdfff7032f0cb0fe
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3116t⟩
theorem c3116tll_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tll.values = true := by
  decide +kernel
theorem c3116tlr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tlr.values = true := by
  decide +kernel
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3116tll c3116tlr (by decide +kernel) c3116tll_closed c3116tlr_closed
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 1135180477
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0cb03e03f4ff1ffc70fd0fc40f1c3c4ccc00c0c0cf3333f1
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 1141580477
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f10fc7fccf330fcc03c7ff03033cf000c0cf03fc0ccc
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff40fd3fc7ff1c3f4ffd
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 1144780477
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4ccc00c0c0cf033ccc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf032c0f80fdcfc4ff1ffc70fd
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 1151180477
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff103f73f1c3c43f13fc4fccff30ccc00c0c0cf3300f1
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3cff8c33f3cf032c0f8ffd0ff73fdfff70fe
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 2370388477
noncomputable def c3121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc803203f70fd03c4030c030c0cc3c7032
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3121t⟩
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  decide +kernel
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 3650388477
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0c40f100c0c3030330f1
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333cff2f3c83f2cfcbff2
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 6210388477
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c0333fcbff230cc3f2c3f7032c3c403030300f103f73f2
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 8770388477
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4f0c03c70f1303030c00c000cc03330c
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 12610388477
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfc83ff230cc8c032330c8cf3230ff4c0fd333f43c0c000c0300c003c4cffd
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c330f0fc3cfccfcffcf3cf3ccfcf3f33cf0cf3333cc3cc0c0f
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 2) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 15170388477
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2c3f70f103f7c0c00c0c0c03c7032
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 1093596477
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540026676d0b000999d0000d7a4a06b6a8133b340000000ca04000266d7952daa04cecd0002cdafb242da004cecd21680000b2400000000600002800050cada00002c9216a8133b34
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x85a004cdb6eb6801336db000a04cdaae1638000483000136bd20cb6801336dbb56c002613805b266d83eb42c00261380550000382b42c99b6b06d5b266dac1b42c0000e08aa38000483
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24467921601) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1339b5e99b40048000), (unpackWindows 12 3 5 0xb56d685805b56d585aa5b56b6842d02da002a80028000), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 2) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24467921601) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 1096796477
noncomputable def c3128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7801fe6c015e9cff9b1ef78135e6c7bde01cf9b0af78135e6c2bde007f9b0af7800de6c7bde00379b0002800050c000000006039628000180000b98cf890af78073e6c
noncomputable def c3128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef781bb7f1015e39edfc405781bb7f12f2c04e7f15fcb0009ae52bde06edfc4000273199501540027275fcb000068d0000000ca0400046692817f2c000e655fcb0000fa5
noncomputable def c3128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2184796177025) c3128tll c3128tlr
noncomputable def c3128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e2731b4e7bf80026d59efe0000b36000b9fedfc405500003827bf8000ed3805783fb7f12bde0fedfc4af7a6bb7f17bde39edfc4057a6bb7f17bde9aedfc5ef783fb7f1
noncomputable def c3128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1efe001fddb01789cff76defe0135ddb7bf801cf76cafe0135ddb2bf8007f76cafe000dddb7bf8003776c00066334832bf804e6df8aa38000483000a04e62acafe0073ddb
noncomputable def c3128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129766910846) c3128trl c3128trr
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753647728625) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9cfc00f8139026b98cc039a731001a00240018000), (unpackWindows 10 3 5 0x1efe15fc0178fe59ef795ef015e02a80028000), c3128t⟩
theorem c3128tll_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tll.values = true := by
  decide +kernel
theorem c3128tlr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tlr.values = true := by
  decide +kernel
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2184796177025) c3128tll c3128tlr (by decide +kernel) c3128tll_closed c3128tlr_closed
theorem c3128trl_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128trl.values = true := by
  decide +kernel
theorem c3128trr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128trr.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129766910846) c3128trl c3128trr (by decide +kernel) c3128trl_closed c3128trr_closed
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 2) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753647728625) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 1099996477
noncomputable def c3129tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd7a4a061aa8133c5c0000000ca04b8a8133c5c00000000600002800050c000b36bf092b8a8133c5c
noncomputable def c3129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd43499deb0755c2677ac1c43499deb0405c2677ac10154002667710d000999dd434002667715c2677ac1
noncomputable def c3129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40294293) c3129tll c3129tlr
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86a004cefacb880133bebae2004cefac0004daf4832a8e000120e1a38000483000a04cdaaf55c000984e017099b60fb15c000984e86a0000349b10d0000382d4340000e0ab880000d262e2004cf4db10d000984e
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1339b5e99b40048000), (unpackWindows 14 3 5 0x350d621ad5718ae005c4355ae2a5c561a857102e2002a80028000), c3129t⟩
theorem c3129tll_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tll.values = true := by
  decide +kernel
theorem c3129tlr_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tlr.values = true := by
  decide +kernel
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40294293) c3129tll c3129tlr (by decide +kernel) c3129tll_closed c3129tlr_closed
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 2) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 1109596477
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c0fd0c03033cc000c033300fcc03fcc
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3cc0cc03f30cfccc3ce300c8c0ce33338cfce
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 2) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 1119196477
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0fd033f40ffd0ff3000f1000c0300c0cf300ff1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30fccc03f30cfcf303333338c3ce33f383333
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 1125596477
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0ff333fcc003c730cc0cf30300c000c33030cc03333cc
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fccc3fe33ff8c03e33ff4c032303fb3033
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 1141596477
noncomputable def c3133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc43fcc003c4300c000c033f00ffc033cc
noncomputable def c3133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf30330cfccc3fe03ff4c032303f8cffe
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3133t⟩
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tl.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tr.values = true := by
  decide +kernel
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 1151196477
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcccffe303f8c3fecc0cc0ffd03fc4c0fd0ff3000300c03033cc003c4c032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 1160692477
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30cf032f3c400d03380f1c3c4c0c00c3030f030cf1
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 1160772477
noncomputable def c3136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c3136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c3136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3136tll c3136tlr
noncomputable def c3136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c3136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3cecf380cefff7032c03b0ce
noncomputable def c3136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3136trl c3136trr
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3136t⟩
theorem c3136tll_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tll.values = true := by
  decide +kernel
theorem c3136tlr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tlr.values = true := by
  decide +kernel
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3136tll c3136tlr (by decide +kernel) c3136tll_closed c3136tlr_closed
theorem c3136trl_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136trl.values = true := by
  decide +kernel
theorem c3136trr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136trr.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3136trl c3136trr (by decide +kernel) c3136trl_closed c3136trr_closed
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 8847044477
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c0cef3c7032c3380f1c3c4c0c00c3030f030cf1
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 21647044477
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c40ccc3330f000c00f03030ccc
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3fc33803330cc00ec0380f2ffc7032c3c80ce
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 1173460477
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303303334c0323033800f1000c033300c030030d
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 2) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 1173468477
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3200c38cc3203334c03230cc8300c0f0303330000c00c300fcc000f1
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfcf3ff3cfccf30f3cf3cf3033cf0ccc3ce30338ccce33f3b3333
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 2) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 1173500477
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0ccc0323033803cd003c40ccd03f3403310ffc0300c0f3c000300ccc030f00cfc00f31
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 2) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 1173540477
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400f13c3c7f0f1fccc0300c000c033303ccc3f00c
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cfc0323033bc0ce3f3f7fcfdfccf40cfd0f3f4c032
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 2) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 1173572477
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333b3033033f4c0323033833cc003c403f0000c033300c0300ff1
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 2) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 1173580477
noncomputable def c3144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc8c032330c800fd003c403f1033f430cc0c0303c0c0ccc000300c0c03c300fcc03ccc
noncomputable def c3144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcf3cf3ccfcf3f33cf0cf3333cc3cccfce33338c3ce33c38c00e33038c30e3033b3033
noncomputable def c3144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c3144tl c3144tr
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c3144t⟩
theorem c3144tl_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tl.values = true := by
  decide +kernel
theorem c3144tr_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tr.values = true := by
  decide +kernel
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c3144tl c3144tr (by decide +kernel) c3144tl_closed c3144tr_closed
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 1176652477
noncomputable def c3145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7031c3300310cc400c3030cf000c0c30f3c00cc
noncomputable def c3145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc338c33c0c800e033b3cd3f370cdc3c40cd0f34032
noncomputable def c3145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3145tl c3145tr
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3145t⟩
theorem c3145tl_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tl.values = true := by
  decide +kernel
theorem c3145tr_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145tr.values = true := by
  decide +kernel
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3145tl c3145tr (by decide +kernel) c3145tl_closed c3145tr_closed
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 1176660477
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f31f3c0c0c00c0c3033c0031
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf032033b0ce0f373cd00340cdc334fcd
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 1176668477
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0cec338fcd0f373cdc0c80f1ccc4f31303003033c3cf00cc70f1
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 1176732477
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7c31f330c310cc4c0cf030cf000c3c30f3c0ccc
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30cf00efff703203383fdcff4cfd03c70f1f3f4ffd
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 1176740477
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3103c4331ccc4f31f3c0c0c00c3c3033c3c31
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce30cfffdc0c80ce0ff73fdf0f4cfdf3f4ffd
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 1176772477
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 1176780477
noncomputable def c3151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff03033cf000c3c3033c0ff0
noncomputable def c3151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc73313cc7c313f33fcc30c4331
noncomputable def c3151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3151tll c3151tlr
noncomputable def c3151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f4ff1c3c43f1cfc7ff1
noncomputable def c3151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0cecf3b00e3ff7ffdc0c80ce
noncomputable def c3151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3151trl c3151trr
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3151t⟩
theorem c3151tll_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tll.values = true := by
  decide +kernel
theorem c3151tlr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tlr.values = true := by
  decide +kernel
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3151tll c3151tlr (by decide +kernel) c3151tll_closed c3151tlr_closed
theorem c3151trl_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151trl.values = true := by
  decide +kernel
theorem c3151trr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151trr.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3151trl c3151trr (by decide +kernel) c3151trl_closed c3151trr_closed
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 8863044477
noncomputable def c3152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c730c3c30c0c00c000cc03030c
noncomputable def c3152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f233cb33200cb0320cc80f2
noncomputable def c3152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3152tll c3152tlr
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3ff0f333fc0f3fccc0f3c3cf330ccf333cf380cec3383ce30cccf3
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3152t⟩
theorem c3152tll_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tll.values = true := by
  decide +kernel
theorem c3152tlr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tlr.values = true := by
  decide +kernel
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3152tll c3152tlr (by decide +kernel) c3152tll_closed c3152tlr_closed
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 21663044477
noncomputable def c3153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133303cccf300cc00c0c0c3c330cc
noncomputable def c3153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ecfc800ec03b0f2c0cb33203c8cf2
noncomputable def c3153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3153tll c3153tlr
noncomputable def c3153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333c0ccc330ccf3ce033b0ce0f38033
noncomputable def c3153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffff3f33ffc3f33ccff330fcf3f
noncomputable def c3153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3153trl c3153trr
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c3153t⟩
theorem c3153tll_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tll.values = true := by
  decide +kernel
theorem c3153tlr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tlr.values = true := by
  decide +kernel
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3153tll c3153tlr (by decide +kernel) c3153tll_closed c3153tlr_closed
theorem c3153trl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153trl.values = true := by
  decide +kernel
theorem c3153trr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153trr.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3153trl c3153trr (by decide +kernel) c3153trl_closed c3153trr_closed
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 1192708477
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d33370f133c7cf1f030c3100c3c3030300f1
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cff3e03fb0fe0cfb33ec0c803ec0f8f3e
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 1192772477
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c43cccf300cc00c3c3030330cc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fb032c3c4c3d33f403e
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 1192780477
noncomputable def c3156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c3156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8c3303fb032c0fb0fe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c3156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c3156tl c3156tr
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3156t⟩
theorem c3156tl_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156tl.values = true := by
  decide +kernel
theorem c3156tr_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156tr.values = true := by
  decide +kernel
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c3156tl c3156tr (by decide +kernel) c3156tl_closed c3156tr_closed
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
