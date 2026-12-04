import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3272M : Machine 4 := unpackMachine4 18663143217
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f03ffcfe0f08cfef0cfc3d33f7c3100c3c3003c7cfd
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 18666343217
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ffc3e33f8fc20f0b3c2ff0bcfe
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 18669543217
noncomputable def c3274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0fff0cccfef3f8c3ff3f7c3d33f7c3100c3c3003c43c2
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3274t⟩
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  decide +kernel
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 18679143217
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3330fccfefff43c2f3f83fd33f7cfd03c4030f0c3c31f0f4ffd
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 18682343217
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ffbcfd0f08cfe03c7c3d00c3c30f0c4cfd
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 18685543217
noncomputable def c3277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe33f7cfd0f080f100c3c30f0c7c3d
noncomputable def c3277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3277t⟩
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  decide +kernel
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 18631151217
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bcfd330bcc203c70f100c3c30c0c4cfd
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc333f0bfc2f03bc33
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 18634351217
noncomputable def c3279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c3279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff303bc0ecf08fc2ff08033
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3279t⟩
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tl.values = true := by
  decide +kernel
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279tr.values = true := by
  decide +kernel
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 18637551217
noncomputable def c3280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c3280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03ffc0e3f0bfc2303b033
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3280t⟩
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tl.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280tr.values = true := by
  decide +kernel
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 1) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 18647151217
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f70f100f7c3000c0c3003c703d
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330fffc2303b3c2f0083c23f0bc0e
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 18650351217
noncomputable def c3282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3330ffc0e0038c0e00cc00233f7cfd03c403030c3c3003f43c2
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  decide +kernel
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 18653551217
noncomputable def c3283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03ffc0ef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  decide +kernel
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 18659951217
noncomputable def c3284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  decide +kernel
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 18663151217
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c0203f70fd33f40f1c3c7c3000c0c30f0c7c3d
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ffc3e33fbfc2cf08fc230fbcfe
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 18666351217
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff30fbc3ecf08fc2ff0b033
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 1) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 18669551217
noncomputable def c3287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3287t⟩
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 1) c3287t.values = true := by
  decide +kernel
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 18679151217
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3ef0ccc3f33f7cfd00c3c3003c43c2
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 18682351217
noncomputable def c3289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbc3e33fbcfe33f7cfd00c3c3003c43c2
noncomputable def c3289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3289t⟩
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tl.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tr.values = true := by
  decide +kernel
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 18685551217
noncomputable def c3290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffcfd0f080f100c3c3033f7c3e
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3290t⟩
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  decide +kernel
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 18624759217
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3330ffc3f33f7cfd00c3c3003c43c2
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 18624775237
noncomputable def c3292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73cc3f33fcc03330cc00c3c3000303cc
noncomputable def c3292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ffcf08fc233f7cfd0f0bfc2
noncomputable def c3292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3292tl c3292tr
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3292t⟩
theorem c3292tl_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tl.values = true := by
  decide +kernel
theorem c3292tr_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tr.values = true := by
  decide +kernel
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3292tl c3292tr (by decide +kernel) c3292tl_closed c3292tr_closed
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 18624775257
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f40f10fc70fd3f33ff00f303f000c3c303fc3fcc
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330ffffdcff4ffd0f0bc3f
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 18624775297
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff300f1c3c73cc00c3c300f30fcc
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffc20f0b3c23f0bc33
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 18624775337
noncomputable def c3295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cffc000c3033f3000c3c300cc3cf0
noncomputable def c3295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7fcc03c43cc3c33f0cf330fcc
noncomputable def c3295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c3295tll c3295tlr
noncomputable def c3295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcfc333ff7ffd0f0bf33
noncomputable def c3295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3295trl c3295trr
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3295t⟩
theorem c3295tll_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tll.values = true := by
  decide +kernel
theorem c3295tlr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tlr.values = true := by
  decide +kernel
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c3295tll c3295tlr (by decide +kernel) c3295tll_closed c3295tlr_closed
theorem c3295trl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trl.values = true := by
  decide +kernel
theorem c3295trr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trr.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3295trl c3295trr (by decide +kernel) c3295trl_closed c3295trr_closed
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 18624775357
noncomputable def c3296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303ccfc300cc3333cf0ffc3f3000c3c3003c3c0c
noncomputable def c3296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f433d3cf7f3d0fc4c3dff3033103c7c3d
noncomputable def c3296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c3296tll c3296tlr
noncomputable def c3296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf330cfc33fff40c20f08f33
noncomputable def c3296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c3296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3296trl c3296trr
noncomputable def c3296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3296tl c3296tr
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3296t⟩
theorem c3296tll_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tll.values = true := by
  decide +kernel
theorem c3296tlr_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tlr.values = true := by
  decide +kernel
theorem c3296tl_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c3296tll c3296tlr (by decide +kernel) c3296tll_closed c3296tlr_closed
theorem c3296trl_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296trl.values = true := by
  decide +kernel
theorem c3296trr_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296trr.values = true := by
  decide +kernel
theorem c3296tr_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3296trl c3296trr (by decide +kernel) c3296trl_closed c3296trr_closed
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3296tl c3296tr (by decide +kernel) c3296tl_closed c3296tr_closed
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 18624775397
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0bcfd0ff43f1ff300f133f43ccf033ccc0fc0030f0c0cf03fc0fcc
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f30ffc3f3fcc33333cfcf3ffccf3f
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 18624775437
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccc3ff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 18624775457
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff3f43c2f0cfffc03c43fc00c3c303ff0cfd
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 18624775497
noncomputable def c3300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fc3c2f0cfc3f33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3300t⟩
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  decide +kernel
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 18624775537
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfd0ff0ffc00c3c300fc3ffc
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 18624775557
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfd0ff0ffc00c3c300fc3ffc
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ffff43c2f0cc0ff
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 18624775597
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f133f7cfd0ff0ffc00c3c3033f3ffc
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 18624783217
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 18631191217
noncomputable def c3305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cfdf3f43c2c3c40fd00c3c3003c70fd
noncomputable def c3305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fcfceff083cecf3bfce
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3305t⟩
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  decide +kernel
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 18634391217
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0800233f7cfd0f0b0f103f7c3000c0c3003c70fd
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00cfc3330ff3ce3f3b0ce00380ce0f3bfce
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 18637591217
noncomputable def c3307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3f43c2cf0b0f100c3c3003c4cfd
noncomputable def c3307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffce0f3b3ce3f3bc33
noncomputable def c3307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3307tl c3307tr
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3307t⟩
theorem c3307tl_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tl.values = true := by
  decide +kernel
theorem c3307tr_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307tr.values = true := by
  decide +kernel
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3307tl c3307tr (by decide +kernel) c3307tl_closed c3307tr_closed
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 18650391217
noncomputable def c3308tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x207dbadb88a5f4a66e2207e299b88a5f8a66e2297c345b480000000c00b2400030039d0d16d2207d299b88
noncomputable def c3308tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25a6b6eb7d02099badf65a666eb7d020adbadf403916eb750000031404d2c00d12564b00344965a516eb7d
noncomputable def c3308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 178203057032) c3308tlll c3308tllr
noncomputable def c3308tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1bae0820008a6816a5a514a6660008a68208019149436000494386863434522ea590d148b8001bad63a
noncomputable def c3308tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xa654a68a9969529a2a68254a68a98082b8a6960209a29a5a5a668a696016ae29a5a5a6b8a696
noncomputable def c3308tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1516807830) c3308tlrl c3308tlrr
noncomputable def c3308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 3229186) c3308tll c3308tlr
noncomputable def c3308trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2964000b0f34b000240d92c00090318d0002c3e095bae2a68258a68a9a99629a2a65a56eb8a9a995bae2a6
noncomputable def c3308trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x169629a96f5a54a6a5be09529a96fa654a6a5be09434696f969003651c039149d535a50d1a5be99434696f
noncomputable def c3308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 402705687) c3308trll c3308trlr
noncomputable def c3308trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x25a6b89f9b0209a27e6e5a6689f9b020ae27e6e995bae96fa658a6a5bd695bae96f8256eba5be5a5149f9b
noncomputable def c3308trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x969adb96bc05ab6e5af020adb96bc08266e5af02045b96be5a516e5af01699b96be5a666e5af
noncomputable def c3308trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1494672815) c3308trrl c3308trrr
noncomputable def c3308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139958266223) c3308trl c3308trr
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 97008591526) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0x6eb8a64a6ae29a2adb99b45b4520d1003000), (unpackWindows 13 2 6 0x969a658255a5020a5901600e18d64b34b006000), c3308t⟩
theorem c3308tlll_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tlll.values = true := by
  decide +kernel
theorem c3308tllr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tllr.values = true := by
  decide +kernel
theorem c3308tll_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 178203057032) c3308tlll c3308tllr (by decide +kernel) c3308tlll_closed c3308tllr_closed
theorem c3308tlrl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tlrl.values = true := by
  decide +kernel
theorem c3308tlrr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tlrr.values = true := by
  decide +kernel
theorem c3308tlr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1516807830) c3308tlrl c3308tlrr (by decide +kernel) c3308tlrl_closed c3308tlrr_closed
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 3229186) c3308tll c3308tlr (by decide +kernel) c3308tll_closed c3308tlr_closed
theorem c3308trll_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trll.values = true := by
  decide +kernel
theorem c3308trlr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trlr.values = true := by
  decide +kernel
theorem c3308trl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 402705687) c3308trll c3308trlr (by decide +kernel) c3308trll_closed c3308trlr_closed
theorem c3308trrl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trrl.values = true := by
  decide +kernel
theorem c3308trrr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trrr.values = true := by
  decide +kernel
theorem c3308trr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1494672815) c3308trrl c3308trrr (by decide +kernel) c3308trrl_closed c3308trrr_closed
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139958266223) c3308trl c3308trr (by decide +kernel) c3308trl_closed c3308trr_closed
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 97008591526) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 18663191217
noncomputable def c3309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff3ffbffef0cfcfd0f080f100c3c3033f43fe
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3309t⟩
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  decide +kernel
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 18666391217
noncomputable def c3310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0bc0233f7cfd0f0b0f103f7c3000c0c3003c70fd
noncomputable def c3310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330ff3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3310t⟩
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tl.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310tr.values = true := by
  decide +kernel
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 18669591217
noncomputable def c3311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffffef0cfc3f0ffbcfd0f080f100c3c3033f4ffe
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3311t⟩
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  decide +kernel
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 18679191217
noncomputable def c3312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c20ff83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c3312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffffbc3330fccff
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3312t⟩
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tl.values = true := by
  decide +kernel
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312tr.values = true := by
  decide +kernel
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 18682391217
noncomputable def c3313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe0f083fe3ff8cfd00c3c3003c7cfd
noncomputable def c3313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3313tl c3313tr
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3313t⟩
theorem c3313tl_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tl.values = true := by
  decide +kernel
theorem c3313tr_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tr.values = true := by
  decide +kernel
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3313tl c3313tr (by decide +kernel) c3313tl_closed c3313tr_closed
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 18685591217
noncomputable def c3314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc33fe3cffbf3fe3c3f7f0fd000c3f030003c403c2
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3314t⟩
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tl.values = true := by
  decide +kernel
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 18624799217
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cfcfd0f080f100c3c3033f4c3f
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 18691847237
noncomputable def c3316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff33bfc2333bc33cf0b0f10f0bc3100c300c03c4fc2
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3316t⟩
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  decide +kernel
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 18691847257
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080c2c3083c2f0c40f100c300c00c70f1
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc33ff08ccef33bc33
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 18691847277
noncomputable def c3318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f100083c230c7c3100c000cc0300f1
noncomputable def c3318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff333bcceff080cec338033
noncomputable def c3318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3318tl c3318tr
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3318t⟩
theorem c3318tl_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tl.values = true := by
  decide +kernel
theorem c3318tr_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318tr.values = true := by
  decide +kernel
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 1) c3318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3318tl c3318tr (by decide +kernel) c3318tl_closed c3318tr_closed
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 18691847297
noncomputable def c3319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0f10f0b3c230c7c3100c000cc0300f1
noncomputable def c3319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03ffcce033b0ce3338033
noncomputable def c3319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3319tl c3319tr
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3319t⟩
theorem c3319tl_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tl.values = true := by
  decide +kernel
theorem c3319tr_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319tr.values = true := by
  decide +kernel
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3319tl c3319tr (by decide +kernel) c3319tl_closed c3319tr_closed
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 18691847357
noncomputable def c3320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30bc3103c403100c000cc030c31
noncomputable def c3320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f30fcc330338ccef33bc33
noncomputable def c3320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3320tl c3320tr
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3320t⟩
theorem c3320tl_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tl.values = true := by
  decide +kernel
theorem c3320tr_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320tr.values = true := by
  decide +kernel
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3320tl c3320tr (by decide +kernel) c3320tl_closed c3320tr_closed
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 18691847377
noncomputable def c3321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2000b002300bc3103c700c00c000c30c70f1
noncomputable def c3321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0cfc3330fcccef3380ce3f0bfc2c338033
noncomputable def c3321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3321tl c3321tr
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3321t⟩
theorem c3321tl_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tl.values = true := by
  decide +kernel
theorem c3321tr_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321tr.values = true := by
  decide +kernel
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3321tl c3321tr (by decide +kernel) c3321tl_closed c3321tr_closed
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 18691847397
noncomputable def c3322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03ffcce30cfc3303c43c200c300cf0c4cce
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3322t⟩
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  decide +kernel
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 18691847457
noncomputable def c3323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c203c70f10f08c3100c003cc0f3c31
noncomputable def c3323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fccceff080cec33bcce
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  decide +kernel
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 18691847477
noncomputable def c3324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f130083c230c7c3100c003cc0f00f1
noncomputable def c3324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff333bcceff080cec33b033
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  decide +kernel
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 18691847497
noncomputable def c3325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03fcc33333bccef0ccfc20f0b3c203c4030c0f3c31c3c7fc2
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3325t⟩
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  decide +kernel
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 18691847557
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43c20fc4cf1f3c4ff1f0c43fccff00fc00c303cc3f00f1
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3330fcfcef3383ceff3bc3f
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 18691847577
noncomputable def c3327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2330bcc20f080f100c303cf0c70f1
noncomputable def c3327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33ff08ccef33bc33
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3327t⟩
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tl.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tr.values = true := by
  decide +kernel
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 18695055217
noncomputable def c3328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff33bfc2333bc33cf0b00d0f080f100c3c31c3c4fc2
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3328t⟩
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  decide +kernel
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 18698247217
noncomputable def c3329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc203c70f100c0c31f0c4002
noncomputable def c3329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff333bccec0380cec338033
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3329t⟩
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  decide +kernel
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 18701447217
noncomputable def c3330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ffc33f338c33c0fffc2cf08fc2c3c4030f0c40f10f08cce
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3330t⟩
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  decide +kernel
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 18707847257
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f0c40f1c3c4f0c00c030ccc33f0c
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ffcce3f0bfc2333bc33
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 18707847277
noncomputable def c3332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c20f080f1c3c40c23c33f0c00c030ccc33c31
noncomputable def c3332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0fff338c333f0bfc2333bc33
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3332t⟩
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  decide +kernel
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 18707847337
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b780b46d98adf46d1b662b480002810000000ca040005ad328101a346d2cb00031696b440000000060000052d699801a202d2cb00033696b44
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd1596967db3456da59f6c0030003897000d6b4e25c068d2d65cf3456da368f8d15800048300016994c08d158005a2634565a368f8068800058f
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b59b4b1696a36802d2d69b68d2d1a00140018000), (unpackWindows 4 3 5 0x1a268ac0030000), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 2) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 18707847377
noncomputable def c3334tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6530200018894c080005b112817ae602d1b65eb9d1b46d9019f46d2cb1eb480002810000000060000052d8898019e02d2cb00000003281
noncomputable def c3334tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf596969e333d6da5a78c0030003797000d6c45e5c067d2d85c733d6da36938cf58000483000c5a5b0f80033696c3e33d65a36938067800058f
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890534648358) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14b61b4b1696a36802d2d88b68d2d1a00140018000), (unpackWindows 4 3 5 0x19e67ac0030000), c3334t⟩
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tl.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tr.values = true := by
  decide +kernel
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890534648358) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 18707847477
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc20f080f1c3c4cc23cf3f3c00c033cccf3c31
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03f30fc0fff338c333f0bfc2333bc33
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 1) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 18723847237
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c43c203c70f133c4cccf33300c00c3030f033c31
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fffffbc3330fc3fecff8cfe3f0bfc2f3f8ffe
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 1) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 18723847257
noncomputable def c3337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cc2f3083c2f0c40f100c3c0cc0c70f1
noncomputable def c3337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc33ff08cfef3fbc33
noncomputable def c3337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3337tl c3337tr
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3337t⟩
theorem c3337tl_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tl.values = true := by
  decide +kernel
theorem c3337tr_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337tr.values = true := by
  decide +kernel
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3337tl c3337tr (by decide +kernel) c3337tl_closed c3337tr_closed
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 18723847277
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f1c0083c230c7c3100c0c0cf0300f1
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff33fbcfeff080fec3f8033
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 18723847297
noncomputable def c3339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0f10f0b3c230c7c3100c0c0cf0300f1
noncomputable def c3339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03ffcfe03fb0fe33fb033
noncomputable def c3339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3339tl c3339tr
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3339t⟩
theorem c3339tl_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tl.values = true := by
  decide +kernel
theorem c3339tr_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339tr.values = true := by
  decide +kernel
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3339tl c3339tr (by decide +kernel) c3339tl_closed c3339tr_closed
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 18723847337
noncomputable def c3340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbcfef0cfc3103c4c0c00c000cf0303c2
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3340t⟩
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  decide +kernel
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 18723847397
noncomputable def c3341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f03ffcfef0ccc3f03c43c200c3c0cf0c4cfe
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3341t⟩
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  decide +kernel
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 18723847457
noncomputable def c3342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfef0ccc3f03c43c200c3c3cf0c4cfe
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  decide +kernel
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 18723847477
noncomputable def c3343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f1f0083c230c7c3100c0c3cf0f00f1
noncomputable def c3343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff33fbcfeff080fec3fb033
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3343t⟩
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tl.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tr.values = true := by
  decide +kernel
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 18723847497
noncomputable def c3344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfef0ccc3f03c43c200c3c3cf0c4cfe
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  decide +kernel
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 18723847537
noncomputable def c3345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c03f0f0f03fc
noncomputable def c3345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33fbcfef0cc0ff
noncomputable def c3345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3345tl c3345tr
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3345t⟩
theorem c3345tl_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345tl.values = true := by
  decide +kernel
theorem c3345tr_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345tr.values = true := by
  decide +kernel
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 1) c3345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3345tl c3345tr (by decide +kernel) c3345tl_closed c3345tr_closed
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 18723847577
noncomputable def c3346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcfef0ccc3f03c43c200c3c3cf0c4cfe
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3346t⟩
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 1) c3346t.values = true := by
  decide +kernel
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 18723847597
noncomputable def c3347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03fc3c233fbc3100c3c3c03c7cfe
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3347t⟩
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  decide +kernel
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 18730247217
noncomputable def c3348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc203c70f100c0c31f0c7c02
noncomputable def c3348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ff33fbcfef0f80fec3fb033
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3348t⟩
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  decide +kernel
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
noncomputable def c3349M : Machine 4 := unpackMachine4 18733447217
noncomputable def c3349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3330ffc3f0f08cfe00c3c3103c7cfe
noncomputable def c3349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3349t⟩
theorem c3349t_closed : every (GhostNGram.checkLocal c3349M c3349S 1) c3349t.values = true := by
  decide +kernel
noncomputable def c3349 : VerifiedNonhalting4 := ⟨c3349M,
  GhostNGram.check_neverHalts c3349M c3349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3349t_closed)⟩
noncomputable def c3350M : Machine 4 := unpackMachine4 18739847237
noncomputable def c3350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c3350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffc3330fc0ffff08cfe0f0b3c23f0bcfe
noncomputable def c3350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3350tl c3350tr
noncomputable def c3350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3350t⟩
theorem c3350tl_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tl.values = true := by
  decide +kernel
theorem c3350tr_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350tr.values = true := by
  decide +kernel
theorem c3350t_closed : every (GhostNGram.checkLocal c3350M c3350S 1) c3350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3350tl c3350tr (by decide +kernel) c3350tl_closed c3350tr_closed
noncomputable def c3350 : VerifiedNonhalting4 := ⟨c3350M,
  GhostNGram.check_neverHalts c3350M c3350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3350t_closed)⟩
noncomputable def c3351M : Machine 4 := unpackMachine4 18739847297
noncomputable def c3351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f0c40f1c3c4fcc00c03cccf33fcc
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ffcfe3f0bfc233fbc33
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3351t⟩
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  decide +kernel
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 18739847337
noncomputable def c3352tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b780b56d98adf56d5b662b480002810000000ca040005ad328101a356d6cb000316b6b440000000060000056d699801a202d6cb000336b6b44
noncomputable def c3352tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd1596b67db3456dad9f6c0030003897000d6b4e25c068d6d65cf3456dab6af8d15800048300016994c08d158005aa634565ab6af8068800058f
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15b59b5b16b6ab6a02d6d69b6ad2d5a00140018000), (unpackWindows 4 3 5 0x1a268ac0030000), c3352t⟩
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tl.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352tr.values = true := by
  decide +kernel
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 2) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 18739847477
noncomputable def c3353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbcfef0cfc3103c4ffc00c03fcfff03c2
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3353t⟩
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  decide +kernel
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 18739847497
noncomputable def c3354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffcfef0cfc3f0f0bc3103c4ffc00c03fcfff0cfe
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3354t⟩
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  decide +kernel
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 18739847537
noncomputable def c3355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f10fc43c23ff3ffc00c03f00ff3c31
noncomputable def c3355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3355t⟩
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  decide +kernel
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 18739847577
noncomputable def c3356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f80f10fc43c23ff3ffc00c03f00ff3c31
noncomputable def c3356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef0cc0ff
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3356t⟩
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tl.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356tr.values = true := by
  decide +kernel
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 1) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 18739847597
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cc03c23c3fbf0fefcff3f031000c033fc3cff000f1
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 2) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 18746247217
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff83c200c3c3103c4cfe
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 18749447217
noncomputable def c3359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cccfef3f80f100c3c310f08c3f
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3359t⟩
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  decide +kernel
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 18752647217
noncomputable def c3360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0fff0cffc2c0ccc3fcf0bc020f0b0f100c00f13008fc2
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3360t⟩
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  decide +kernel
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 18944647237
noncomputable def c3361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0bc3330ff0f10f08ccc00c300c03c73c2
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3361t⟩
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 1) c3361t.values = true := by
  decide +kernel
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 18944655257
noncomputable def c3362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0bc3330ff00d0f080f100c0cccc3c73c2
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3362t⟩
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  decide +kernel
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 18944671257
noncomputable def c3363tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f13c33000f1c03c430cc000c000f0c03c330cc
noncomputable def c3363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c200f0b03c230f0bc00d30fc7c3f1300370002
noncomputable def c3363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c3363tll c3363tlr
noncomputable def c3363trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333ff0800333c0cc3fc2c3f08cfc2f3f0b3fc2
noncomputable def c3363trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff00fff03ff30ffc30ff3c0fc00ffc03ff30ff
noncomputable def c3363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c3363trl c3363trr
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3363t⟩
theorem c3363tll_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tll.values = true := by
  decide +kernel
theorem c3363tlr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tlr.values = true := by
  decide +kernel
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c3363tll c3363tlr (by decide +kernel) c3363tll_closed c3363tlr_closed
theorem c3363trl_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trl.values = true := by
  decide +kernel
theorem c3363trr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363trr.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c3363trl c3363trr (by decide +kernel) c3363trl_closed c3363trr_closed
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 2) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 18944695257
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d3f300f1c034f3000c0c300cc0ccc
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfff33c3343c2f0cfcf3
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 18944719257
noncomputable def c3365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083f1003700d3333ccc00c00f003300f1
noncomputable def c3365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cfc3330fccff
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3365t⟩
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tl.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tr.values = true := by
  decide +kernel
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 18944775257
noncomputable def c3366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0fc703dff303cc3f300f13330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c3366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c2f0ccffd0ff73fdfff7c3f
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3366t⟩
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  decide +kernel
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 18944799257
noncomputable def c3367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd03f43f1c0f70fdff303cc3f30ccc00c03f0f3300f1
noncomputable def c3367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcff3ffcfcf3f0cccf30fcfc3f
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3367t⟩
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  decide +kernel
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 18947847277
noncomputable def c3368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc03bc3330fc3c2cf080f100c0cccc3c4fc2
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3368t⟩
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  decide +kernel
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 18951047277
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f1030b0c2333003100c00ccc3300f1
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00fcc3f03fcc333f0800ec03bc33
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 18954247277
noncomputable def c3370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c3370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03bfc2003b3c2ffc40020f08fc2
noncomputable def c3370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3370tll c3370tlr
noncomputable def c3370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc033f0ccfcec3383cecf3bfce
noncomputable def c3370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3370trl c3370trr
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3370t⟩
theorem c3370tll_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tll.values = true := by
  decide +kernel
theorem c3370tlr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tlr.values = true := by
  decide +kernel
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3370tll c3370tlr (by decide +kernel) c3370tll_closed c3370tlr_closed
theorem c3370trl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trl.values = true := by
  decide +kernel
theorem c3370trr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370trr.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3370trl c3370trr (by decide +kernel) c3370trl_closed c3370trr_closed
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 18957447277
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038fc2ff083c23fc7ff1cf083f103c70f1333003003c30f0f3333f1
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffc3330fffcecf38fce00cc0ff
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 18967047277
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e0308f3103c43c230c4fcc00c4ccc00c00cc0f30331
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30ffcf300fc33ffccfc333ccf0cecc380ce30cccf3
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 1) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 18973447277
noncomputable def c3373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0383f10f0800e3333ccc00c00f003300f1
noncomputable def c3373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cfc3330fccff
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3373t⟩
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tl.values = true := by
  decide +kernel
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373tr.values = true := by
  decide +kernel
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 1) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 19005447277
noncomputable def c3374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f83fec0f83f10f080feff303cc3f30ccc00c03f0f3300f1
noncomputable def c3374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcff3ffcfcf3f0cccf30fcfc3f
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3374t⟩
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tl.values = true := by
  decide +kernel
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374tr.values = true := by
  decide +kernel
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 1) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 18944647337
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10f08fcc3333cccff3030c3c30c0c00c000cf033f0c
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3fccfcf330fff3f
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 1) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 18944663357
noncomputable def c3376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc30d00c0ccc03c43c2
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3376t⟩
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 1) c3376t.values = true := by
  decide +kernel
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 18944671357
noncomputable def c3377tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc2033080f31003c4030d00f300fcc000c000cc0c3300331
noncomputable def c3377tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc303f00cfc0f3f0cfcc3ff30c0ccf0330c3cc003f
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c3377t⟩
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tl.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tr.values = true := by
  decide +kernel
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 18944679357
noncomputable def c3378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328133d604b6381f85812d8e0c61604b63830ba8009b54000000006000678009b2c7aea0026d50003012d8e0
noncomputable def c3378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc61604db154cf58136c557e1604db15718c25b1c2d019e96c70b4cfc25b1c2d7e3096c70b40030136c3d
noncomputable def c3378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39524761) c3378tll c3378tlr
noncomputable def c3378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f858009ab77aea0002a9f0ba8000aa733d60026adc067800058f0000d8ccc08cf580004835d6a000120c0030003797
noncomputable def c3378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc2f00025b6c06c00096db7af00025b6f18c012d5c7019e04b571ccfc012d5c77e3004b571c00325b17cf
noncomputable def c3378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3403090533047) c3378trl c3378trr
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x25b1025a00240018000), (unpackWindows 11 3 5 0x18c61f8c19f8c2eaf5d4067e30b7e1667ac0030000), c3378t⟩
theorem c3378tll_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tll.values = true := by
  decide +kernel
theorem c3378tlr_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tlr.values = true := by
  decide +kernel
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39524761) c3378tll c3378tlr (by decide +kernel) c3378tll_closed c3378tlr_closed
theorem c3378trl_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378trl.values = true := by
  decide +kernel
theorem c3378trr_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378trr.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3403090533047) c3378trl c3378trr (by decide +kernel) c3378trl_closed c3378trr_closed
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 18944695357
noncomputable def c3379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33ccc0f30fccf0300cc00c000c3030ccc
noncomputable def c3379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c34f0dfc34c0d0cc40f10037c0d
noncomputable def c3379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c3379tll c3379tlr
noncomputable def c3379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcff3ffcc03ffccccf330cfc333ccfcf3
noncomputable def c3379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c3379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3379trl c3379trr
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3379t⟩
theorem c3379tll_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tll.values = true := by
  decide +kernel
theorem c3379tlr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tlr.values = true := by
  decide +kernel
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c3379tll c3379tlr (by decide +kernel) c3379tll_closed c3379tlr_closed
theorem c3379trl_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trl.values = true := by
  decide +kernel
theorem c3379trr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379trr.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3379trl c3379trr (by decide +kernel) c3379trl_closed c3379trr_closed
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 1) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 18944703357
noncomputable def c3380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f33fcc00c7ccc00c00cc33303cc
noncomputable def c3380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fc340c20f0830d0034c0df034f0d
noncomputable def c3380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3380tll c3380tlr
noncomputable def c3380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c3380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3380trl c3380trr
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3380t⟩
theorem c3380tll_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tll.values = true := by
  decide +kernel
theorem c3380tlr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tlr.values = true := by
  decide +kernel
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3380tll c3380tlr (by decide +kernel) c3380tll_closed c3380tlr_closed
theorem c3380trl_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380trl.values = true := by
  decide +kernel
theorem c3380trr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380trr.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3380trl c3380trr (by decide +kernel) c3380trl_closed c3380trr_closed
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 1) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 18944719357
noncomputable def c3381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310f30fccff30ccc00c00f00333ccc
noncomputable def c3381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c200cff0d0fc430d3c340c2
noncomputable def c3381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3381tll c3381tlr
noncomputable def c3381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30ffcf33ccff3333ccff3
noncomputable def c3381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3381trl c3381trr
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3381t⟩
theorem c3381tll_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tll.values = true := by
  decide +kernel
theorem c3381tlr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tlr.values = true := by
  decide +kernel
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3381tll c3381tlr (by decide +kernel) c3381tll_closed c3381tlr_closed
theorem c3381trl_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381trl.values = true := by
  decide +kernel
theorem c3381trr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381trr.values = true := by
  decide +kernel
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3381trl c3381trr (by decide +kernel) c3381trl_closed c3381trr_closed
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 1) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
noncomputable def c3382M : Machine 4 := unpackMachine4 18944735357
noncomputable def c3382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2f0ccc3f03c433d00c0cf033303fd
noncomputable def c3382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3382t⟩
theorem c3382t_closed : every (GhostNGram.checkLocal c3382M c3382S 1) c3382t.values = true := by
  decide +kernel
noncomputable def c3382 : VerifiedNonhalting4 := ⟨c3382M,
  GhostNGram.check_neverHalts c3382M c3382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3382t_closed)⟩
noncomputable def c3383M : Machine 4 := unpackMachine4 18944759357
noncomputable def c3383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4fccff33ccc00c00cc33303cc
noncomputable def c3383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cc0c20cf4f3dfcf43c2
noncomputable def c3383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3383tll c3383tlr
noncomputable def c3383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3fc33f30ffc3fffcccf3f3ccff300fcf3f
noncomputable def c3383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3383tl c3383tr
noncomputable def c3383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3383t⟩
theorem c3383tll_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tll.values = true := by
  decide +kernel
theorem c3383tlr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tlr.values = true := by
  decide +kernel
theorem c3383tl_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3383tll c3383tlr (by decide +kernel) c3383tll_closed c3383tlr_closed
theorem c3383tr_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383tr.values = true := by
  decide +kernel
theorem c3383t_closed : every (GhostNGram.checkLocal c3383M c3383S 1) c3383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3383tl c3383tr (by decide +kernel) c3383tl_closed c3383tr_closed
noncomputable def c3383 : VerifiedNonhalting4 := ⟨c3383M,
  GhostNGram.check_neverHalts c3383M c3383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3383t_closed)⟩
noncomputable def c3384M : Machine 4 := unpackMachine4 18944775357
noncomputable def c3384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3310f30fccff30ccc00c00f00333ccc
noncomputable def c3384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230cff3d0fc433d3cf40c2
noncomputable def c3384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3384tll c3384tlr
noncomputable def c3384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcff3fccccf3f3cfff3
noncomputable def c3384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c3384trl c3384trr
noncomputable def c3384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c3384tl c3384tr
noncomputable def c3384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3384t⟩
theorem c3384tll_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tll.values = true := by
  decide +kernel
theorem c3384tlr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tlr.values = true := by
  decide +kernel
theorem c3384tl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3384tll c3384tlr (by decide +kernel) c3384tll_closed c3384tlr_closed
theorem c3384trl_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384trl.values = true := by
  decide +kernel
theorem c3384trr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384trr.values = true := by
  decide +kernel
theorem c3384tr_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c3384trl c3384trr (by decide +kernel) c3384trl_closed c3384trr_closed
theorem c3384t_closed : every (GhostNGram.checkLocal c3384M c3384S 1) c3384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c3384tl c3384tr (by decide +kernel) c3384tl_closed c3384tr_closed
noncomputable def c3384 : VerifiedNonhalting4 := ⟨c3384M,
  GhostNGram.check_neverHalts c3384M c3384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3384t_closed)⟩
noncomputable def c3385M : Machine 4 := unpackMachine4 18944783357
noncomputable def c3385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffdf3f43fd03f4f3dfcf4cfd0fc7fcc03c7ccc00c0ccc3f3033d
noncomputable def c3385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff330f0bc33f3ccf3f
noncomputable def c3385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3385tl c3385tr
noncomputable def c3385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3385t⟩
theorem c3385tl_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tl.values = true := by
  decide +kernel
theorem c3385tr_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385tr.values = true := by
  decide +kernel
theorem c3385t_closed : every (GhostNGram.checkLocal c3385M c3385S 1) c3385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3385tl c3385tr (by decide +kernel) c3385tl_closed c3385tr_closed
noncomputable def c3385 : VerifiedNonhalting4 := ⟨c3385M,
  GhostNGram.check_neverHalts c3385M c3385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3385t_closed)⟩
noncomputable def c3386M : Machine 4 := unpackMachine4 18944791357
noncomputable def c3386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330800f100cf40fcc000c030cc00f300f31
noncomputable def c3386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f03cfc3ff33c0cc30f30cfcc303f
noncomputable def c3386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c3386tl c3386tr
noncomputable def c3386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c3386t⟩
theorem c3386tl_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tl.values = true := by
  decide +kernel
theorem c3386tr_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386tr.values = true := by
  decide +kernel
theorem c3386t_closed : every (GhostNGram.checkLocal c3386M c3386S 2) c3386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c3386tl c3386tr (by decide +kernel) c3386tl_closed c3386tr_closed
noncomputable def c3386 : VerifiedNonhalting4 := ⟨c3386M,
  GhostNGram.check_neverHalts c3386M c3386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3386t_closed)⟩
noncomputable def c3387M : Machine 4 := unpackMachine4 18944799357
noncomputable def c3387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c2f0ccf3d0fc433dfcf4fccff30ccc00c03f0f3300f1
noncomputable def c3387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c3387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3387tl c3387tr
noncomputable def c3387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3387t⟩
theorem c3387tl_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tl.values = true := by
  decide +kernel
theorem c3387tr_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387tr.values = true := by
  decide +kernel
theorem c3387t_closed : every (GhostNGram.checkLocal c3387M c3387S 1) c3387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3387tl c3387tr (by decide +kernel) c3387tl_closed c3387tr_closed
noncomputable def c3387 : VerifiedNonhalting4 := ⟨c3387M,
  GhostNGram.check_neverHalts c3387M c3387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3387t_closed)⟩
noncomputable def c3388M : Machine 4 := unpackMachine4 18951047377
noncomputable def c3388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3c200c0ccc03c430e
noncomputable def c3388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3388t⟩
theorem c3388t_closed : every (GhostNGram.checkLocal c3388M c3388S 1) c3388t.values = true := by
  decide +kernel
noncomputable def c3388 : VerifiedNonhalting4 := ⟨c3388M,
  GhostNGram.check_neverHalts c3388M c3388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3388t_closed)⟩
noncomputable def c3389M : Machine 4 := unpackMachine4 18954247377
noncomputable def c3389tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ccfc33030cc0033300cccc33303f030fc300f0000c000f000fc3c3f0
noncomputable def c3389tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc4fff133fc7cff10ffc7c3f103fc703f1c03c403f130fc70ff1
noncomputable def c3389tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3389tlll c3389tllr
noncomputable def c3389tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f08c3c23030bc0c200f0bc3020030b030200008030230c0b00c2
noncomputable def c3389tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c38c30efff08000e00c383fc2cff08cfc203f0b0fc2f3f08ffc2
noncomputable def c3389tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c3389tlrl c3389tlrr
noncomputable def c3389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c3389tll c3389tlr
noncomputable def c3389trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3b0fcec0f38c3cef0f3800cec0338f30e0cc3b330efcc3803ce
noncomputable def c3389trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03cc003f3c0cff033003cfffce000cf3fcef3f383fce3ff383033
noncomputable def c3389trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c3389trll c3389trlr
noncomputable def c3389trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ffcc3ff3c3fff0ff00fff00ff0c3fff03f0c0fcf03f003ff30ff
noncomputable def c3389trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffcf3ff0cfff33fffcffccfff
noncomputable def c3389trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246783) c3389trrl c3389trrr
noncomputable def c3389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196671) c3389trl c3389trr
noncomputable def c3389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c3389tl c3389tr
noncomputable def c3389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3389t⟩
theorem c3389tlll_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tlll.values = true := by
  decide +kernel
theorem c3389tllr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tllr.values = true := by
  decide +kernel
theorem c3389tll_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3389tlll c3389tllr (by decide +kernel) c3389tlll_closed c3389tllr_closed
theorem c3389tlrl_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tlrl.values = true := by
  decide +kernel
theorem c3389tlrr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tlrr.values = true := by
  decide +kernel
theorem c3389tlr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c3389tlrl c3389tlrr (by decide +kernel) c3389tlrl_closed c3389tlrr_closed
theorem c3389tl_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c3389tll c3389tlr (by decide +kernel) c3389tll_closed c3389tlr_closed
theorem c3389trll_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trll.values = true := by
  decide +kernel
theorem c3389trlr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trlr.values = true := by
  decide +kernel
theorem c3389trl_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c3389trll c3389trlr (by decide +kernel) c3389trll_closed c3389trlr_closed
theorem c3389trrl_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trrl.values = true := by
  decide +kernel
theorem c3389trrr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trrr.values = true := by
  decide +kernel
theorem c3389trr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246783) c3389trrl c3389trrr (by decide +kernel) c3389trrl_closed c3389trrr_closed
theorem c3389tr_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196671) c3389trl c3389trr (by decide +kernel) c3389trl_closed c3389trr_closed
theorem c3389t_closed : every (GhostNGram.checkLocal c3389M c3389S 2) c3389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c3389tl c3389tr (by decide +kernel) c3389tl_closed c3389tr_closed
noncomputable def c3389 : VerifiedNonhalting4 := ⟨c3389M,
  GhostNGram.check_neverHalts c3389M c3389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3389t_closed)⟩
noncomputable def c3390M : Machine 4 := unpackMachine4 18963847377
noncomputable def c3390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30cccf330c0c00c00f00033c0c
noncomputable def c3390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383c203c43f1000800e
noncomputable def c3390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3390tll c3390tlr
noncomputable def c3390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffcf3ffcc333fc38033f0cff33
noncomputable def c3390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3390trl c3390trr
noncomputable def c3390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3390tl c3390tr
noncomputable def c3390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3390t⟩
theorem c3390tll_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tll.values = true := by
  decide +kernel
theorem c3390tlr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tlr.values = true := by
  decide +kernel
theorem c3390tl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3390tll c3390tlr (by decide +kernel) c3390tll_closed c3390tlr_closed
theorem c3390trl_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390trl.values = true := by
  decide +kernel
theorem c3390trr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390trr.values = true := by
  decide +kernel
theorem c3390tr_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3390trl c3390trr (by decide +kernel) c3390trl_closed c3390trr_closed
theorem c3390t_closed : every (GhostNGram.checkLocal c3390M c3390S 1) c3390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3390tl c3390tr (by decide +kernel) c3390tl_closed c3390tr_closed
noncomputable def c3390 : VerifiedNonhalting4 := ⟨c3390M,
  GhostNGram.check_neverHalts c3390M c3390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3390t_closed)⟩
noncomputable def c3391M : Machine 4 := unpackMachine4 18970247377
noncomputable def c3391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3830e3c38c0e0f0800ef0383f1ff300f1f33003003c0ccc3f30002
noncomputable def c3391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fff33f0cc333f3ccf3f
noncomputable def c3391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3391tl c3391tr
noncomputable def c3391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3391t⟩
theorem c3391tl_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tl.values = true := by
  decide +kernel
theorem c3391tr_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391tr.values = true := by
  decide +kernel
theorem c3391t_closed : every (GhostNGram.checkLocal c3391M c3391S 1) c3391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3391tl c3391tr (by decide +kernel) c3391tl_closed c3391tr_closed
noncomputable def c3391 : VerifiedNonhalting4 := ⟨c3391M,
  GhostNGram.check_neverHalts c3391M c3391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3391t_closed)⟩
noncomputable def c3392M : Machine 4 := unpackMachine4 18973447377
noncomputable def c3392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f300cc00c00f00fc0ccc
noncomputable def c3392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff0e00cc30e0fc43020f08f0e
noncomputable def c3392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3392tll c3392tlr
noncomputable def c3392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffff300ffcf33ccff3303cc3f3
noncomputable def c3392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3392trl c3392trr
noncomputable def c3392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3392tl c3392tr
noncomputable def c3392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3392t⟩
theorem c3392tll_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tll.values = true := by
  decide +kernel
theorem c3392tlr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tlr.values = true := by
  decide +kernel
theorem c3392tl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3392tll c3392tlr (by decide +kernel) c3392tll_closed c3392tlr_closed
theorem c3392trl_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392trl.values = true := by
  decide +kernel
theorem c3392trr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392trr.values = true := by
  decide +kernel
theorem c3392tr_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3392trl c3392trr (by decide +kernel) c3392trl_closed c3392trr_closed
theorem c3392t_closed : every (GhostNGram.checkLocal c3392M c3392S 1) c3392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3392tl c3392tr (by decide +kernel) c3392tl_closed c3392tr_closed
noncomputable def c3392 : VerifiedNonhalting4 := ⟨c3392M,
  GhostNGram.check_neverHalts c3392M c3392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3392t_closed)⟩
noncomputable def c3393M : Machine 4 := unpackMachine4 18989447377
noncomputable def c3393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3e0f083f10c0833eff303cc3f30ccc00c03f0f3300f1
noncomputable def c3393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fcff3ffcfcf303cccf30fcfc3f
noncomputable def c3393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3393tl c3393tr
noncomputable def c3393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3393t⟩
theorem c3393tl_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tl.values = true := by
  decide +kernel
theorem c3393tr_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393tr.values = true := by
  decide +kernel
theorem c3393t_closed : every (GhostNGram.checkLocal c3393M c3393S 1) c3393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3393tl c3393tr (by decide +kernel) c3393tl_closed c3393tr_closed
noncomputable def c3393 : VerifiedNonhalting4 := ⟨c3393M,
  GhostNGram.check_neverHalts c3393M c3393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3393t_closed)⟩
noncomputable def c3394M : Machine 4 := unpackMachine4 18995847377
noncomputable def c3394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e0c080f10fc43c23f30cccf3303f000c00f00333fcc
noncomputable def c3394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330ffcf3fccc0f30fccf3f
noncomputable def c3394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3394tl c3394tr
noncomputable def c3394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3394t⟩
theorem c3394tl_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tl.values = true := by
  decide +kernel
theorem c3394tr_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394tr.values = true := by
  decide +kernel
theorem c3394t_closed : every (GhostNGram.checkLocal c3394M c3394S 1) c3394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3394tl c3394tr (by decide +kernel) c3394tl_closed c3394tr_closed
noncomputable def c3394 : VerifiedNonhalting4 := ⟨c3394M,
  GhostNGram.check_neverHalts c3394M c3394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3394t_closed)⟩
noncomputable def c3395M : Machine 4 := unpackMachine4 18999047377
noncomputable def c3395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e033c403c200cf83fcc000c030cc0cf3000f1
noncomputable def c3395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0ccfc3f3f003fcfff33c3ccfcf33cfcc303f
noncomputable def c3395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3395tl c3395tr
noncomputable def c3395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c3395t⟩
theorem c3395tl_closed : every (GhostNGram.checkLocal c3395M c3395S 2) c3395tl.values = true := by
  decide +kernel
theorem c3395tr_closed : every (GhostNGram.checkLocal c3395M c3395S 2) c3395tr.values = true := by
  decide +kernel
theorem c3395t_closed : every (GhostNGram.checkLocal c3395M c3395S 2) c3395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3395tl c3395tr (by decide +kernel) c3395tl_closed c3395tr_closed
noncomputable def c3395 : VerifiedNonhalting4 := ⟨c3395M,
  GhostNGram.check_neverHalts c3395M c3395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3395t_closed)⟩
noncomputable def c3396M : Machine 4 := unpackMachine4 19002247377
noncomputable def c3396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10c08fccff300f13333ccc00c03f003303cc
noncomputable def c3396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fe0f0833e3cf8cfe
noncomputable def c3396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c3396tll c3396tlr
noncomputable def c3396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f33fcfff303cccf3f0ccf33fccfcf3
noncomputable def c3396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c3396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c3396trl c3396trr
noncomputable def c3396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3396tl c3396tr
noncomputable def c3396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3396t⟩
theorem c3396tll_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tll.values = true := by
  decide +kernel
theorem c3396tlr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tlr.values = true := by
  decide +kernel
theorem c3396tl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c3396tll c3396tlr (by decide +kernel) c3396tll_closed c3396tlr_closed
theorem c3396trl_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396trl.values = true := by
  decide +kernel
theorem c3396trr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396trr.values = true := by
  decide +kernel
theorem c3396tr_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c3396trl c3396trr (by decide +kernel) c3396trl_closed c3396trr_closed
theorem c3396t_closed : every (GhostNGram.checkLocal c3396M c3396S 1) c3396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3396tl c3396tr (by decide +kernel) c3396tl_closed c3396tr_closed
noncomputable def c3396 : VerifiedNonhalting4 := ⟨c3396M,
  GhostNGram.check_neverHalts c3396M c3396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3396t_closed)⟩
noncomputable def c3397M : Machine 4 := unpackMachine4 19005447377
noncomputable def c3397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0cc33e0fc43c23cf8fccff30ccc00c03f0f3300f1
noncomputable def c3397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff303cfcf330fff3f
noncomputable def c3397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3397tl c3397tr
noncomputable def c3397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3397t⟩
theorem c3397tl_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tl.values = true := by
  decide +kernel
theorem c3397tr_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397tr.values = true := by
  decide +kernel
theorem c3397t_closed : every (GhostNGram.checkLocal c3397M c3397S 1) c3397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3397tl c3397tr (by decide +kernel) c3397tl_closed c3397tr_closed
noncomputable def c3397 : VerifiedNonhalting4 := ⟨c3397M,
  GhostNGram.check_neverHalts c3397M c3397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3397t_closed)⟩
noncomputable def c3398M : Machine 4 := unpackMachine4 18944647397
noncomputable def c3398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccccf3f0cc3f10f08333ff303cc3f30ccc00c00f0f3300f1
noncomputable def c3398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfcc3f3fcfff3f0fff3f
noncomputable def c3398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3398tl c3398tr
noncomputable def c3398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3398t⟩
theorem c3398tl_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tl.values = true := by
  decide +kernel
theorem c3398tr_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398tr.values = true := by
  decide +kernel
theorem c3398t_closed : every (GhostNGram.checkLocal c3398M c3398S 1) c3398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3398tl c3398tr (by decide +kernel) c3398tl_closed c3398tr_closed
noncomputable def c3398 : VerifiedNonhalting4 := ⟨c3398M,
  GhostNGram.check_neverHalts c3398M c3398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3398t_closed)⟩
noncomputable def c3399M : Machine 4 := unpackMachine4 18944695437
noncomputable def c3399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337ffc03c7cfc3cf3f3c33f0ffc
noncomputable def c3399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c3399tll c3399tlr
noncomputable def c3399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffccfcf3ffcc3c20f34fcdff37c33
noncomputable def c3399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c3399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3399trl c3399trr
noncomputable def c3399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3399tl c3399tr
noncomputable def c3399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3399t⟩
theorem c3399tll_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tll.values = true := by
  decide +kernel
theorem c3399tlr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tlr.values = true := by
  decide +kernel
theorem c3399tl_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c3399tll c3399tlr (by decide +kernel) c3399tll_closed c3399tlr_closed
theorem c3399trl_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399trl.values = true := by
  decide +kernel
theorem c3399trr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399trr.values = true := by
  decide +kernel
theorem c3399tr_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3399trl c3399trr (by decide +kernel) c3399trl_closed c3399trr_closed
theorem c3399t_closed : every (GhostNGram.checkLocal c3399M c3399S 1) c3399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3399tl c3399tr (by decide +kernel) c3399tl_closed c3399tr_closed
noncomputable def c3399 : VerifiedNonhalting4 := ⟨c3399M,
  GhostNGram.check_neverHalts c3399M c3399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3399t_closed)⟩
noncomputable def c3400M : Machine 4 := unpackMachine4 18944703437
noncomputable def c3400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3ff030f3f3000c3c30f3c3c3c
noncomputable def c3400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337c0d0c34f0d03c400d3ff3ffc00c4c0d
noncomputable def c3400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3400tll c3400tlr
noncomputable def c3400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fccccf3f3ccc33f0cc0c23f37fcd0f08f33
noncomputable def c3400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c3400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c3400trl c3400trr
noncomputable def c3400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3400tl c3400tr
noncomputable def c3400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3400t⟩
theorem c3400tll_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tll.values = true := by
  decide +kernel
theorem c3400tlr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tlr.values = true := by
  decide +kernel
theorem c3400tl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3400tll c3400tlr (by decide +kernel) c3400tll_closed c3400tlr_closed
theorem c3400trl_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trl.values = true := by
  decide +kernel
theorem c3400trr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400trr.values = true := by
  decide +kernel
theorem c3400tr_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c3400trl c3400trr (by decide +kernel) c3400trl_closed c3400trr_closed
theorem c3400t_closed : every (GhostNGram.checkLocal c3400M c3400S 1) c3400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3400tl c3400tr (by decide +kernel) c3400tl_closed c3400tr_closed
noncomputable def c3400 : VerifiedNonhalting4 := ⟨c3400M,
  GhostNGram.check_neverHalts c3400M c3400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3400t_closed)⟩
noncomputable def c3401M : Machine 4 := unpackMachine4 18944719437
noncomputable def c3401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cfcf3ffcffcf30f0bc3333ccc3f
noncomputable def c3401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3401tl c3401tr
noncomputable def c3401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3401t⟩
theorem c3401tl_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tl.values = true := by
  decide +kernel
theorem c3401tr_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401tr.values = true := by
  decide +kernel
theorem c3401t_closed : every (GhostNGram.checkLocal c3401M c3401S 1) c3401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3401tl c3401tr (by decide +kernel) c3401tl_closed c3401tr_closed
noncomputable def c3401 : VerifiedNonhalting4 := ⟨c3401M,
  GhostNGram.check_neverHalts c3401M c3401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3401t_closed)⟩
noncomputable def c3402M : Machine 4 := unpackMachine4 18944775437
noncomputable def c3402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ccc3ff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3402t⟩
theorem c3402t_closed : every (GhostNGram.checkLocal c3402M c3402S 1) c3402t.values = true := by
  decide +kernel
noncomputable def c3402 : VerifiedNonhalting4 := ⟨c3402M,
  GhostNGram.check_neverHalts c3402M c3402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3402t_closed)⟩
noncomputable def c3403M : Machine 4 := unpackMachine4 18944783437
noncomputable def c3403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f0bc3330fccff
noncomputable def c3403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3403tl c3403tr
noncomputable def c3403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3403t⟩
theorem c3403tl_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tl.values = true := by
  decide +kernel
theorem c3403tr_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403tr.values = true := by
  decide +kernel
theorem c3403t_closed : every (GhostNGram.checkLocal c3403M c3403S 1) c3403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3403tl c3403tr (by decide +kernel) c3403tl_closed c3403tr_closed
noncomputable def c3403 : VerifiedNonhalting4 := ⟨c3403M,
  GhostNGram.check_neverHalts c3403M c3403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3403t_closed)⟩
noncomputable def c3404M : Machine 4 := unpackMachine4 18944799437
noncomputable def c3404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c3404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3404tl c3404tr
noncomputable def c3404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3404t⟩
theorem c3404tl_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tl.values = true := by
  decide +kernel
theorem c3404tr_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404tr.values = true := by
  decide +kernel
theorem c3404t_closed : every (GhostNGram.checkLocal c3404M c3404S 1) c3404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3404tl c3404tr (by decide +kernel) c3404tl_closed c3404tr_closed
noncomputable def c3404 : VerifiedNonhalting4 := ⟨c3404M,
  GhostNGram.check_neverHalts c3404M c3404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
