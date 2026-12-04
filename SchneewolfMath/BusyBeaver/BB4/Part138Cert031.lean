import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3069M : Machine 4 := unpackMachine4 815091277
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c307c0dc0cbc0100c0c0cf0300c1
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3e3ccbf3230f8c33
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 824691277
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d3cc3400c1cf030f00103304300ccc0303330000c00330cccc03c0c
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf3cf3cc30f3cc0fb3033cc3cc033230cc8cccd303340ccd300c8303e
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 779891297
noncomputable def c3071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320ccb0c1f0340323007c0100c0c0cf0300c1
noncomputable def c3071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03330cccf3c038c0e3ccbf32003bc0e
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3071t⟩
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  decide +kernel
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 811891297
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb0c1f034c323007c0100c0c0cf0300c1
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3c0f8c3e3ccbf3200fbc3e
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 821491297
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf073001003040cc10f3c0300c000c00f300c3c03c0c
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3300cccf330c3ccc03e3fc3403cd00cc8cf3e
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 831091297
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0cc80c1c304c0d3033c0c00c000cc030c01
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f80333ccbf3200fb033
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 770291337
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3f034332303003000300c1
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 770291357
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3f0343320304030303000d
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 779891377
noncomputable def c3077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbc0d00cb032f0040c100c0c0cf0330c1
noncomputable def c3077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cf00e3ccbf320038c0e
noncomputable def c3077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3077tl c3077tr
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3077t⟩
theorem c3077tl_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tl.values = true := by
  decide +kernel
theorem c3077tr_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077tr.values = true := by
  decide +kernel
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3077tl c3077tr (by decide +kernel) c3077tl_closed c3077tr_closed
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 799091377
noncomputable def c3078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc800e00cc0c100c0c0c3007c0d
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3078t⟩
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  decide +kernel
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 811891377
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330f833200fbc3e30c80c1f037c0c00c0c0cf007c32
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 2050291397
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0cc8cf303040303033c0d
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 8450291397
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0cc8cf303040303033c0d
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 14850291397
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03ffc340cd0cc8c0c030433000c0c303cc3c0d
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 21250291397
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03f0ccbccdff34cf3f0340c10f04c0c00c00f03c33f0d
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 22530291397
noncomputable def c3084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0cc8cf303040303033c0d
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3084t⟩
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  decide +kernel
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 770291437
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffcd0cc8cf3f3343cdf037f0d3334fcd
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 779891457
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0c1f037c0100c0c3cf0f00c1
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 811891457
noncomputable def c3087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f037c3c00c0c3cf007c32
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3087t⟩
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  decide +kernel
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 776691477
noncomputable def c3088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef037c010307c3c00c0c3cc004c32
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3088t⟩
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  decide +kernel
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 779891477
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c307c0dc0cbc0100c0c3cf0f00c1
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0eccc8f32fccbc0e
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 783091477
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0c1f037c323007c0100c0c3cf0f00c1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3303bc0efcc800ec038033
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 789491477
noncomputable def c3091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef037c010304c3c00c003cf0f0c32
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  decide +kernel
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 792691477
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc323038c0d030400df0f003000f0c3cf007c0d
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 795891477
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc333038332003bc0e00c80c1f037c3c00c0c3cf007c32
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 808691477
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f037c3c00c0c3cf007c32
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 811891477
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f037c3c00c0c3cf007c32
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 815091477
noncomputable def c3096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f037c3c00c0c3cf007c32
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3096t⟩
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  decide +kernel
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 821491477
noncomputable def c3097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0fbc330ccbc0df0c8c3ef004cfcf3f3c3c00c0c3c03f00c1
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3097t⟩
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 1) c3097t.values = true := by
  decide +kernel
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 779891497
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c307c0dc0cbc0100c0c3cf0f00c1
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0e3ccbf323038c33
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 811891497
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30cc8c3ef0f80c1f037c3c00c0c3cf007c32
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 770291537
noncomputable def c3100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3ff37f0df3343320f040fc0304c3c00c03f03cf3c0d
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3100t⟩
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  decide +kernel
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 770291557
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fc340cd0cc80c100c033030f3c0d
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 776691577
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc332033800d00c0c3c0307c0d
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 779891577
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cb0320cc80c1c307c3c00c0c3cf007c0d
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef338c33f0380ce003b00e303b0ce
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 789491577
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fc3433203380c100c033030f3c0d
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 792691577
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0307cc1003430100c0c3cf007f01
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333cccf0e00c833230380ce
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 795891577
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80ce030403030f3c0d
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 799091577
noncomputable def c3107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf300cc3330c3833200380cef0340c13304c0100c0c3c3c07f0d
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3107t⟩
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  decide +kernel
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 805491577
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc80fe030403030f3c0d
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 811891577
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f3fbc3303f8c3ef0f8cfef0c80c1f037c3c00c0c3cf004332
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 821491577
noncomputable def c3110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccbccdff340fef0340c10f04c3c00c03f03cf3f0d
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3110t⟩
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  decide +kernel
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 824691577
noncomputable def c3111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc332f337fcd03f83c1f034f3c00c0c3c0307f0d
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3111t⟩
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  decide +kernel
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 2050291597
noncomputable def c3112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33203cccf30304c0d00c003c30f3c0d
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3112t⟩
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  decide +kernel
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 3330291597
noncomputable def c3113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33233cc00d00c0c3c0307c0d
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3113t⟩
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  decide +kernel
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 8450291597
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc3433233cc0c100c033030f3c0d
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 11010291597
noncomputable def c3115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0cc8cf3030403030f3c0d
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3115t⟩
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  decide +kernel
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 14850291597
noncomputable def c3116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0cc8cf3030403030f3c0d
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3116t⟩
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  decide +kernel
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 16130291597
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc33203cccf30304c0d00c003c30f3c0d
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 21250291597
noncomputable def c3118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff0ccbccdff34cf3f0340c10f04c3c00c03f03cf3f0d
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3118t⟩
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  decide +kernel
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 22530291597
noncomputable def c3119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff303fc332f337fcd33cc3c1f034f3c00c0c3c0307f0d
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3119t⟩
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  decide +kernel
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 25090291597
noncomputable def c3120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33cc3f30ccbf0d33340f3f0340c13034c3c00c003c0cf0f0d
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3120t⟩
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  decide +kernel
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 779899217
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8c0d003700df037c01030700100c000130070c1
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33303bc0ef0cff32003b332f0c83323ccb00e
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 789499277
noncomputable def c3122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc332f03403230380c1003400100c000cf004c0d
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3122t⟩
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  decide +kernel
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 789499397
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc03330cc00e00c83323038c0d030400d30040300030001f007c0d
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 789499477
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0040c10037c3c00c003c30f0001
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f038c33f0cc33200c8c32f0c8c0e
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 789499597
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccf330380320cc8c3330340c1003400100c003cf007c0d
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 8479099217
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3003cc0e00c833230cc00d3037c0100c00010307c0d
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 21279099217
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d0f07fc10037f01030400100c00f0f007cc1
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc03f30ccf3333cc332303bfcdfc37ccd00c8f0e
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 811899217
noncomputable def c3128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc3330fbc320ccbc3ef03400d3037c0100c00010304032
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3128t⟩
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  decide +kernel
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 821499397
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x34c0d3f07cc10f07fc10307c01fc040cc00c00f00004cc1
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30cccf3e30ccf3330f80320ccbccd3c37f0dff3433e
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 821499597
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cc10034c0df007f0100c00fc00040c1
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf30cc8c3efc34ccd00c8f3e
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 8511099217
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0307cc10037c0100c03300007f01
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30ccf3333ccc3efc340320cc8f3e
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 21311099217
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d0f07fc10037f01030400100c03f0f007cc1
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ff30ccf3333cc33230fbfcdfc37ccd00c8f3e
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 779907217
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33038f32fccbc0e0ccbc0dc0c80c100c3c01c307332
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 789507277
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3323038c330307c0d00c000cf004032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 789507397
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc00e30380330307c0d00c000c3004332
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 789507477
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef037c010304c3c00c003cf0f0c32
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 789507597
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc00e30380f33037c0d00c003c0304332
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 8479107217
noncomputable def c3138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3038cf3f0340300304332
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  decide +kernel
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 21279107217
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc03f3c383323038cf3f337c0dfc340c100c00f00f07fcd
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 811907217
noncomputable def c3140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f037c3200c3c010304332
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3140t⟩
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  decide +kernel
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 821507397
noncomputable def c3141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0f04fc1f0340c100c00f00330cc1
noncomputable def c3141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33333cc33eff3433230f8f3e
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  decide +kernel
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 821507597
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d33340c100c00f003f03c1
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc33eff3433230f8f3e
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 8511107217
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8c3e33cfc0d00c03300307f0d
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 21311107217
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc0ff3cf833230f8cf3f337c0dfc340c100c03f00f07fcd
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 2059915217
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cf33307c0d00c30300304332
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 2069515217
noncomputable def c3146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3303ff0d0cc830e0304cc100c3030ccc3c0d
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3146t⟩
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  decide +kernel
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 2091915217
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33ccc0f3cfbcf20cfbf3e0ccbcc1f0340c100c30303304cf2
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 2101515217
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c133043c103c30f000c3030ccc33f0
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c332fc37ccdff3433e
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 2107915217
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0304cc13f070f000c3030ccc33f0
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f33ccff3303c0f2f337fcd0cc833e
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 2111115217
noncomputable def c3150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccf3003c33efc3433203cfc0d3304c0dccc0030c0c03300304f0d
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3150t⟩
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 1) c3150t.values = true := by
  decide +kernel
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 4613515217
noncomputable def c3151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10030430c1cc30700f0000c0c030003c0f001
noncomputable def c3151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3200cc80f320fccbf0cdf0f04f00d3c334c032
noncomputable def c3151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c3151tll c3151tlr
noncomputable def c3151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303300c38c30ef0c38300effcc8c0f2f03cb300e
noncomputable def c3151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f0cc3f330f3cc3c300f0cfccf3f3fcfcf300f
noncomputable def c3151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c3151trl c3151trr
noncomputable def c3151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c3151tl c3151tr
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3151t⟩
theorem c3151tll_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151tll.values = true := by
  decide +kernel
theorem c3151tlr_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151tlr.values = true := by
  decide +kernel
theorem c3151tl_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c3151tll c3151tlr (by decide +kernel) c3151tll_closed c3151tlr_closed
theorem c3151trl_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151trl.values = true := by
  decide +kernel
theorem c3151trr_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151trr.values = true := by
  decide +kernel
theorem c3151tr_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c3151trl c3151trr (by decide +kernel) c3151trl_closed c3151trr_closed
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 2) c3151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c3151tl c3151tr (by decide +kernel) c3151tl_closed c3151tr_closed
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 4645515217
noncomputable def c3152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f337032cccb0c1f037c0100c3c300304ccd
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03c30fcc3ccf3f3cfc3ec3c8c3e30ccc0f
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3152t⟩
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  decide +kernel
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 5909515217
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f03400c10c304f00dcc0073c01000c03030030c33301
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f330cc03330c3cc030e00cc8c00e33038c033
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 5941515217
noncomputable def c3154tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x73c0000283400000000c4010000205c31004000041b0c4010001c011b7dc001dc7cc6df700000000000c0000007e05c30000001f41b0c00771300000401
noncomputable def c3154tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x71c4c46df320477136df8185d1dc4db7d061b4000731b7e07171c4cc6df3104000911b7d0510073df41b2834000011b7d41d71c4c46df3104000931b7d051
noncomputable def c3154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1990684166669) c3154tll c3154tlr
noncomputable def c3154trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1e05c33c4c771c6df31b4e00001b7d4240c00070000cf1300001b7e05c7800006df41b260000000c41c0800005c31070200001b0c41c0801dc00011b4e
noncomputable def c3154trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1dc71b7e04d8c01dc7d061c4f00771f818713c771c6df413630001c000a70fc000781729c3f0077000004cac01dc7e05d32b00771f41b4cac000741b29c3f
noncomputable def c3154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31166877459) c3154trl c3154trr
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500360229145729) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x6df80c6df11b7df41b7cc6c011b7e05db7d06df30000441b0e05c30000c0000), (unpackWindows 4 3 6 0x1dc7001dc0001c0000), c3154t⟩
theorem c3154tll_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tll.values = true := by
  decide +kernel
theorem c3154tlr_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tlr.values = true := by
  decide +kernel
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1990684166669) c3154tll c3154tlr (by decide +kernel) c3154tll_closed c3154tlr_closed
theorem c3154trl_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154trl.values = true := by
  decide +kernel
theorem c3154trr_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154trr.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31166877459) c3154trl c3154trr (by decide +kernel) c3154trl_closed c3154trr_closed
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 2) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500360229145729) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 8450315237
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf303040300033c0d
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 8450315337
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf303040300033c0d
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 8450315537
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cffcd0cc8ff3fc343c1f03403c00c00f00307ccd
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 8450315557
noncomputable def c3158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0cc8cf3030403000f3c0d
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  decide +kernel
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 8450315577
noncomputable def c3159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f233cfc0d00c003c0304332
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  decide +kernel
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 8450315597
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f333cc00f3037c0d00c003c0304332
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 9749515217
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00e00cccf30037c0d00c0c010304332
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 9781515217
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0f0400df034f0100c00f030040c1
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cff3303c033ff3433200f8cf3
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 11029515217
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0038cf3f0340300304332
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 11061515217
noncomputable def c3164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33cc33200f8ff3f337c0dfc340c100c00f00f07fcd
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3164t⟩
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  decide +kernel
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 12309515217
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03333cc00ff03433200c0c01030400e
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 12341515217
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0f07c0dfc34f0100c00f030040c1
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303ccf30cc803e00ccff3
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 14869515217
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0d0304cc13f07cf03fc3f3000c3c3033c3ff0
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f33ccff330fc3320c38fcdf3343cdff34333
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 14901515217
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1f034cc1ffc00c10f04cf0f3c3f3000c3c3003c0ff0
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfcff30ccccf330fffcd0cc83cd3337ccd3f3433e
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 14907915217
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0d3334fc10304cc1f037cf03fc3f3000c3c3033c3ff0
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f33ccff330fc0f20cfbfcd0f34fcd0cc8333
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 14911115217
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc37c0d3c34fc10304cc13034ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f3fcc0f333cc03f0cfbfcd0cc83cd3337ccd3f34333
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 17445515217
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccdf0c83320307c0d00c3c30f004ccd
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf330fbc3ef0ccc3f
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 21250315237
noncomputable def c3172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc33233cc0c100c000c0333c0d
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3172t⟩
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  decide +kernel
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 21250315297
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcff30cc8cf300ffccdf037f0d030403003c00cc0f07fcd
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 21250315337
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc3433233cc0c100c03300333c0d
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 21250315377
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0cc8cf303040300333c0d
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 21250315437
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f04c3c3cf00fc03c3cf000c3c30fcc3ff0
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccf33fccc3f3f37fcdfc34ccdf334332
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 21250315457
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df0340c100c00f003f03c1
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fccf3f337fcd0cc8ff3
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 21250315497
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0cc8cf3030403003f3c0d
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 21250315537
noncomputable def c3179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cffcd0cc8ff3fc343c1f0340fc00c03f00307ccd
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3179t⟩
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  decide +kernel
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 21250315557
noncomputable def c3180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf3ff343323fcfc0dfc340c100c00fc0f07ccd
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3180t⟩
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  decide +kernel
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 21250315577
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff30fc8cf330fffcdfc37ccd030403003f03fcf034332
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 21250315597
noncomputable def c3182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf037f0d33340c100c00f003f03c1
noncomputable def c3182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc3f3ff3433233ccff3
noncomputable def c3182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3182tl c3182tr
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3182t⟩
theorem c3182tl_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tl.values = true := by
  decide +kernel
theorem c3182tr_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182tr.values = true := by
  decide +kernel
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3182tl c3182tr (by decide +kernel) c3182tl_closed c3182tr_closed
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 22549515217
noncomputable def c3183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf330fc3320c38333f037f0d00c00c133040cd
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3183t⟩
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  decide +kernel
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 22581515217
noncomputable def c3184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3f07c0dfc34cc100c00f003043c1
noncomputable def c3184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc333ff343320cf8cf3
noncomputable def c3184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3184tl c3184tr
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3184t⟩
theorem c3184tl_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tl.values = true := by
  decide +kernel
theorem c3184tr_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184tr.values = true := by
  decide +kernel
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3184tl c3184tr (by decide +kernel) c3184tl_closed c3184tr_closed
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 23829515217
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc80ce33cfc0d00c03300307f0d
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 23861515217
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cc33203f8ff3f337c0dfc340c100c03f00f07fcd
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 25090315217
noncomputable def c3187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fc33f0fcc0f333cc03f3334f0dfc34c0d00c00c1f034332
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3187t⟩
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  decide +kernel
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 779931257
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cb0c1f0f4cfdc007c0100c3c30f0300c1
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc333ccbf32f0c8332ccc8c0e
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 811931257
noncomputable def c3189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc33230cbc3230f8cfd0307c3dc004030f0c3c0cf007cfd
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3189t⟩
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  decide +kernel
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 773531277
noncomputable def c3190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc0033c0c03330f00fc3c3000c303003c33f0
noncomputable def c3190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f73c13f07fc13307cc1f0040c1c3043c1
noncomputable def c3190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c3190tll c3190tlr
noncomputable def c3190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03830e003b00e303b3323ccb032fff40320ccbf32
noncomputable def c3190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffccc3333cfcf3c3383ce3c3bf0e033b3ce
noncomputable def c3190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3190trl c3190trr
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3190t⟩
theorem c3190tll_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tll.values = true := by
  decide +kernel
theorem c3190tlr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tlr.values = true := by
  decide +kernel
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c3190tll c3190tlr (by decide +kernel) c3190tll_closed c3190tlr_closed
theorem c3190trl_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trl.values = true := by
  decide +kernel
theorem c3190trr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190trr.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3190trl c3190trr (by decide +kernel) c3190trl_closed c3190trr_closed
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 1) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 776731277
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0cb0c1f0f4cfdc007c0100c3c30f0300c1
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc333ccbf32f0c8332ccc8c0e
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 779931277
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 783131277
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8332f0f4cfdf3f7c010307c0c00c3c3030070c1
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc033c0ccc33c038c0e3ccbf32003bc0e
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 789531277
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c0103070c1c030c0c00c3c300033c0c
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0ef038c33ccc8f3200cb0320ccbf32
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 792731277
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f703dc30403d30f7c0cf007c3000c0c3030300c1
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3303bc0e30cf3323ccb03233f7cfd0ccbf32
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 795931277
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c3233f7cfd00c80c1c307c0c00c3c30f007c3d
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f038c33f0cc00ec038f320ccb332fcc8c0e
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 805531277
noncomputable def c3197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c3197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3197t⟩
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  decide +kernel
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 808731277
noncomputable def c3198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c3198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3198t⟩
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tl.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198tr.values = true := by
  decide +kernel
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 811931277
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0330c1
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c3e0ccb3323ccbc3e
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 815131277
noncomputable def c3200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0330c1
noncomputable def c3200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc3eccc8f32fccbc3e
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3200t⟩
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tl.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200tr.values = true := by
  decide +kernel
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 821531277
noncomputable def c3201tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x3100401d300000d0d0001cf41d3de000073d05de4c4d528011d3d80a1c90000040100054f41d28f000153d074f280006cf41d3ca074d500000a0c0000000000c0074cd000003004d52801216070001b3d074a3c
noncomputable def c3201tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x54a1c0000240c00070000d31301b29d3d075d801de74f41d5e01529d3d075d9529800011d8654a1c00048499354a000007020000000c41c08000041d3d5551d354474f40a401d30000d53500001074f55b401d374f41756
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1104403229) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xf41d00475d3d011d3c00040000c0000), (unpackWindows 8 3 6 0x6c74d50005401d34d52952870001c0000), c3201t⟩
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tl.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201tr.values = true := by
  decide +kernel
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 2) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1104403229) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 824731277
noncomputable def c3202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70c1f0f40fdf033c0100c3c3030300c1
noncomputable def c3202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3e30cccf33ccbf32c0c8332ccc8c3e
noncomputable def c3202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3202tl c3202tr
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3202t⟩
theorem c3202tl_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tl.values = true := by
  decide +kernel
theorem c3202tr_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202tr.values = true := by
  decide +kernel
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3202tl c3202tr (by decide +kernel) c3202tl_closed c3202tr_closed
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 773531297
noncomputable def c3203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f4c0100c3c30f0300c1
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc00eccc8f32fccb00e
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3203t⟩
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  decide +kernel
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 776731297
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233f70c1f0f7cfdf0070013007c0c00c3c3000040c1
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cfc0ec0cfc33c03bf32003b332f0c83323cc8c0e
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 779931297
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f0f4cfdf3f7c010307c0c00c3c3030070c1
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0ccc33003b00eccc8f32fcc8c0e
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 783131297
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f4c0100c3c30f0300c1
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cf03333cc00eccc8f32fccb00e
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 789531297
noncomputable def c3207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3f003bc033fc3f430fd3c3f4033200307f00ccc007f030000c0f0303c030f03d
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c3207t⟩
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 2) c3207t.values = true := by
  decide +kernel
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 792731297
noncomputable def c3208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004c0c00c0c30f0c3c0c
noncomputable def c3208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4c3dc30403dc0f7c3d
noncomputable def c3208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3208tll c3208tlr
noncomputable def c3208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c3208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf033c038c0ef038c33
noncomputable def c3208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3208trl c3208trr
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3208t⟩
theorem c3208tll_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tll.values = true := by
  decide +kernel
theorem c3208tlr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tlr.values = true := by
  decide +kernel
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3208tll c3208tlr (by decide +kernel) c3208tll_closed c3208tlr_closed
theorem c3208trl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208trl.values = true := by
  decide +kernel
theorem c3208trr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208trr.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3208trl c3208trr (by decide +kernel) c3208trl_closed c3208trr_closed
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 795931297
noncomputable def c3209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303230cbcfdf0f4cfd00cbc010307c0c00c3c3030070c1
noncomputable def c3209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33f03b033f0cc00ec038f320ccb332fcc8c0e
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3209t⟩
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tl.values = true := by
  decide +kernel
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tr.values = true := by
  decide +kernel
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 805531297
noncomputable def c3210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c307c3d3033c0c00c0c30f0c0c01
noncomputable def c3210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03ec0cccf33ccbf32f3f4332ccc803e
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3210t⟩
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tl.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210tr.values = true := by
  decide +kernel
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 1) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 808731297
noncomputable def c3211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f4c0100c3c30f0300c1
noncomputable def c3211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc03eccc8f32fccb03e
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3211t⟩
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tl.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211tr.values = true := by
  decide +kernel
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 1) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 811931297
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f0f4cfdf3f7c010307c0c00c3c3030070c1
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3ec0cfc3300fb03eccc8f32fcc8c3e
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 815131297
noncomputable def c3213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccb0c1f0f4cfd3007c0100c3c30f0300c1
noncomputable def c3213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03330cfc33c0f8c3e3ccbf3200fbc3e
noncomputable def c3213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3213tl c3213tr
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3213t⟩
theorem c3213tl_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tl.values = true := by
  decide +kernel
theorem c3213tr_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213tr.values = true := by
  decide +kernel
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3213tl c3213tr (by decide +kernel) c3213tl_closed c3213tr_closed
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 824731297
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x313a809f72901e6000ead4079800068daa92000080400000032013cea027dca713a800054401fa4fbb170f3a800050c00000000600f368000180c4f60002243b8e93eec5c
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f70027e6ef1dc009f9bbee264fbaf5a7550000483000e000e64c00000643829d540013e9bb898011aed3f71f75fb371dc7dd7ecdee2600137f407993eebd6
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071480525) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x9f27dc00100018000), (unpackWindows 11 3 5 0x1dc7407ee3b83f7189d4f3af71301e73aa80038000), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 2) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071480525) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 831131297
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30040c100c3c30f0330c1
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03eccc8f32fccb033
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 770331337
noncomputable def c3216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cfc3d33f7cfd3033c0c00c3c3000300c1
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3216t⟩
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  decide +kernel
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 770331357
noncomputable def c3217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccfdf3f43320304c3d00c3c30f033c3d
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3217t⟩
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  decide +kernel
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 779931377
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0300c1
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 811931377
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c0c00c3c30f007cfd
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 8450331397
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf0fd00cc830f3fc03000c1000c3f0300c030f03d
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 2) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 14850331397
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0cc8cf30307c3d00c3c30f030cfd
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 21250331397
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10f333fccc0c333fc0cfcc33f0ccff3c3f0f0033c3fc30000c3f030fccc3f00c
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3f0fc033f0cfcc30f30f3ccf03f00cc8fcfd3cff4f33d3c0f4fc3d3c3f40f32
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 2) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 22530331397
noncomputable def c3223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cfcfd0cc803f03f40c1f0f4c0c00c3c30f030cfd
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3223t⟩
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  decide +kernel
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 25090331397
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdf0f7fcc0307f3dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0fc3f30cc8cf33fcff3f
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 770331437
noncomputable def c3225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f7cfd0cc80c100c3c30f0f3c3d
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3225t⟩
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  decide +kernel
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 779931457
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc307c3d33f7c0100c3c30f0f00c1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 811931457
noncomputable def c3227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3227t⟩
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  decide +kernel
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 773531477
noncomputable def c3228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f33f0c0f3c3c03c30f000c3030f0c03f0
noncomputable def c3228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc1f0f43c1cf04fc1c304cc1fff3c010307cc1
noncomputable def c3228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c3228tll c3228tlr
noncomputable def c3228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c38f32fcc8c0ef0c8332f3f7ffd30cb332
noncomputable def c3228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f338fce3c3bf0e333bfce
noncomputable def c3228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c3228trl c3228trr
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3228t⟩
theorem c3228tll_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tll.values = true := by
  decide +kernel
theorem c3228tlr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tlr.values = true := by
  decide +kernel
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c3228tll c3228tlr (by decide +kernel) c3228tll_closed c3228tlr_closed
theorem c3228trl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228trl.values = true := by
  decide +kernel
theorem c3228trr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228trr.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c3228trl c3228trr (by decide +kernel) c3228trl_closed c3228trr_closed
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 776731477
noncomputable def c3229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc323038cfd0307c3dc004030f0c3c3cf007cfd
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3229t⟩
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  decide +kernel
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 779931477
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0f30c1
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 783131477
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f0f4cfdf3f7c010307c3c00c3c3030070c1
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc033c0cfc33c038c0e3ccbf32003bc0e
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 789531477
noncomputable def c3232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010304c3c00c3c3000f3c3c
noncomputable def c3232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc332f3f4c32f0c8c0e
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3232t⟩
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tl.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232tr.values = true := by
  decide +kernel
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 1) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
noncomputable def c3233M : Machine 4 := unpackMachine4 792731477
noncomputable def c3233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f4c3c00c0c30f0c3c3c
noncomputable def c3233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3303bc0ef0cfc3203f4cfdf3f4332
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3233t⟩
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  decide +kernel
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 795931477
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c30f0f00c1
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 805531477
noncomputable def c3235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3235t⟩
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  decide +kernel
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 808731477
noncomputable def c3236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3236t⟩
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  decide +kernel
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 811931477
noncomputable def c3237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3237t⟩
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  decide +kernel
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 815131477
noncomputable def c3238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3238t⟩
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  decide +kernel
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 821531477
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcf0040fc00c3c30f0f0cfc
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 824731477
noncomputable def c3240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc332f3f7c3230f80fd0307c3df0f0030f0c0c3cf004cfd
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3240t⟩
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  decide +kernel
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 776731497
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc323038cfd0307c3dc004030f0c3c3cf007cfd
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 779931497
noncomputable def c3242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0f30c1
noncomputable def c3242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0eccc8f32fccbc0e
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3242t⟩
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  decide +kernel
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 783131497
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccb0c1f0f4cfd3007c0100c3c30f0f00c1
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc033c0cfc33c038c0e3ccbf32003bc0e
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 789531497
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0ccc0ef3f4332f03bc3df0040c130f0030f0c003cf0f0cfd
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 792731497
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f4c3c00c0c30f0c3c3c
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc33203f4cfdf3f4c0e
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 795931497
noncomputable def c3246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0ccc0e0cc800ef03bcfdf0f4cfdf004030f0c3c3c0304032
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3246t⟩
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  decide +kernel
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 805531497
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef3f4332f0f80c1f0f7c3c00c3c30f004cfd
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 808731497
noncomputable def c3248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef3f4332f0f80c1f0f7c3c00c3c30f004cfd
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3248t⟩
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  decide +kernel
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 811931497
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 815131497
noncomputable def c3250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef3f4332f0f80c1f0f7c3c00c3c30f004cfd
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3250t⟩
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  decide +kernel
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 824731497
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f0fbc330cc8cfdf3f4c3ef0f7c010304c3c00c3c30f0f00fd
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 770331537
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc33233cfcfd0f07c3d33f7ffd
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 770331557
noncomputable def c3253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f7cfd0cc80c100c3c30f0f3c3d
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3253t⟩
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  decide +kernel
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 779931577
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc3d33f7cfdf0040c100c3c30f0f30c1
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef338c33c038c0eccc8f32fccbc0e
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 789531577
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff3fffcfc3f0333c0fcf3fcfcfffc3fcf0fcfc00330000c3f030fc3c3f03c
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc3cf33cf38f0ce03338ffce3fff4f0fd3cff4f33d03304f03d3fcf40332
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 2) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 811931577
noncomputable def c3256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfcfef0cfc3e0cc8c3e33fbcfdf0f4cfdf004030f0c3c3c0307c32
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3256t⟩
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  decide +kernel
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 821531577
noncomputable def c3257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04f03d0fff3fffc00307f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c3257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0ffe3fff830f303cc8f0fe3cff4fffd00cc8f3fe
noncomputable def c3257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3257tl c3257tr
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3257t⟩
theorem c3257tl_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tl.values = true := by
  decide +kernel
theorem c3257tr_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257tr.values = true := by
  decide +kernel
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 2) c3257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3257tl c3257tr (by decide +kernel) c3257tl_closed c3257tr_closed
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 2050331597
noncomputable def c3258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf3f3f4332f3cc0c1f0f703c00c3c30f0f0cfd
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3258t⟩
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  decide +kernel
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 3330331597
noncomputable def c3259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd00f703df0f7c3c0307c3000c0c3030f30c1
noncomputable def c3259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf3ccbf32f3f4332ccc8cf3
noncomputable def c3259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3259tl c3259tr
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3259t⟩
theorem c3259tl_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tl.values = true := by
  decide +kernel
theorem c3259tr_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259tr.values = true := by
  decide +kernel
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3259tl c3259tr (by decide +kernel) c3259tl_closed c3259tr_closed
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 8450331597
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0304c3df3f0f3cfcf3ffcf0f3cf0ffc033000c3c30fcc033c
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cff3033fccf03cfffd0ccbcfdfcf4cfd3ff4cf3
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 14850331597
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfd0cc8cf30307c3d00c3c30f0f0cfd
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 16130331597
noncomputable def c3262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfd0cc8cf30307c3d00c3c30f0f0cfd
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3262t⟩
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  decide +kernel
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 21250331597
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdfff00c10f07cfc0ff03f000c3c30f0f0ffc
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cc3f33ff7ffd0cc8ff3
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 22530331597
noncomputable def c3264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c3264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0cc8cf30ff4ffdfff4ff3
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3264t⟩
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  decide +kernel
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 25090331597
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3d33f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcff30cc8cf30fcccff
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 779939217
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33038f32fccbc0e0ccbc3dc0c80c100c3c01c307332
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 789539277
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c1c307c3d3033c0c00c000cc033c01
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 789539477
noncomputable def c3268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3303bc320ccbc0ef0f7c010304c3c00c003cf0f0c32
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3268t⟩
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  decide +kernel
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 789539577
noncomputable def c3269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3307f30100307f0c10f0f3f001000c003300c0f3fc01
noncomputable def c3269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ccf30e0033830f300cc8f00e3c0f4fc3d3ccf4fc0e
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c3269t⟩
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tl.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tr.values = true := by
  decide +kernel
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 811939217
noncomputable def c3270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc3ef0fbc33f0f7c3200c3c010304332
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3270t⟩
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  decide +kernel
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
