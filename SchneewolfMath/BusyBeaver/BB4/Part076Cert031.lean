import SchneewolfMath.BusyBeaver.BB4Partition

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
