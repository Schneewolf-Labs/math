import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c4107M : Machine 4 := unpackMachine4 10051116677
noncomputable def c4107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff200cc30df0c8f3c00c0c3c03c7f32
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  decide +kernel
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 10115116677
noncomputable def c4108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc8033fcc830df0c8f3c00c0c3c03c40f2
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  decide +kernel
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 8963140677
noncomputable def c4109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3cf7f3df0c8cf1f3c7c3c00c0c3c03c433d
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4109t⟩
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  decide +kernel
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 9007948677
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c8c3d0cf4f3d30f033100c0cf03fc00f1
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf33f8ffef3c8ff2ffcbc0f
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 9027156677
noncomputable def c4111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf40f13cc7f31c3c4c3c0cc7cf000c0cf0c0f3331
noncomputable def c4111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf330fcc3c33fffd30cb3fdfcf43fd3ff7c32
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4111t⟩
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tl.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tr.values = true := by
  decide +kernel
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 9091156677
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c3030f00f1
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccc3303fc32ccf40fdc3f4c03
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 9667156677
noncomputable def c4113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8cf3f3cc33d3cf7c3c00c0c3c03c7f3d
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4113t⟩
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  decide +kernel
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 9731156677
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf7c3100c3c3030f00f1
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc3333f7cfdf0c8cf3
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 8963180677
noncomputable def c4115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff203c433d00c0c3c3cf3c32
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4115t⟩
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  decide +kernel
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 9091188677
noncomputable def c4116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c3f203cbcf2ffcbc3203f43fd03c403030f0f3c0cf7f32
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  decide +kernel
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 9219188677
noncomputable def c4117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10cf43fd30f0f3c00c0cf03fc0331
noncomputable def c4117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3fff203cbcf20fc83c3
noncomputable def c4117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4117tl c4117tr
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117tl_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tl.values = true := by
  decide +kernel
theorem c4117tr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tr.values = true := by
  decide +kernel
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4117tl c4117tr (by decide +kernel) c4117tl_closed c4117tr_closed
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 9347188677
noncomputable def c4118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffc80f2f3c83c3f0c80f10cf4c3c00c03303cf3f32
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4118t⟩
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  decide +kernel
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 9411188677
noncomputable def c4119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10cf4c3c00c0cf03fc0f3c
noncomputable def c4119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333c3f2fcc80f2f3cbff2
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4119t⟩
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tl.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tr.values = true := by
  decide +kernel
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 9475188677
noncomputable def c4120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffc80f2f3c80c30cc833df0c8f3c00c0c3c03c7f32
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4120t⟩
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  decide +kernel
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 9539188677
noncomputable def c4121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000fcf2ffc8303fcc833df0c8f3c00c0c3c03c40f2
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4121t⟩
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  decide +kernel
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 9859188677
noncomputable def c4122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fcc33df0c8f3c00c0c3c03c7f32
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4122t⟩
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  decide +kernel
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 10115188677
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbcf20fc83f3fcc833df0c8f3c00c0c3c03c40f2
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 10179188677
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fcc33df0c8f3c00c0c3c03c7f32
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 9347196677
noncomputable def c4125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030c0f10cf4c3c00c03303cf3c32
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4125t⟩
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  decide +kernel
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 9475196677
noncomputable def c4126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030c33df0c8f3c00c0c3c03c4332
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4126t⟩
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  decide +kernel
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 9667196677
noncomputable def c4127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff203cc33df0c8f3c00c0c3c03c7f32
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4127t⟩
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  decide +kernel
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 10115196677
noncomputable def c4128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cc3f2ffc83f3fcc833df0c8f3c00c0c3c03c7cf2
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4128t⟩
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  decide +kernel
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 10246244677
noncomputable def c4129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c4129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0efc38ccff0cbc0e0fc4ff1ffc430e
noncomputable def c4129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4129tl c4129tr
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4129t⟩
theorem c4129tl_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tl.values = true := by
  decide +kernel
theorem c4129tr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tr.values = true := by
  decide +kernel
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4129tl c4129tr (by decide +kernel) c4129tl_closed c4129tr_closed
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 10249444677
noncomputable def c4130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38ccf03c403030f3c32
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4130t⟩
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  decide +kernel
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 10636644677
noncomputable def c4131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffcbcf20fc830efcc80f1f0c8c3c00c03303cf00f2
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  decide +kernel
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 10639844677
noncomputable def c4132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fff20c383c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4132t⟩
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  decide +kernel
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 10959844677
noncomputable def c4133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c380f303c403030f3c32
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4133t⟩
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  decide +kernel
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 11279844677
noncomputable def c4134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003c30cf00c38f0ce003cc00f103fc4303c000c003f00cff0f032
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4134t⟩
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134t.values = true := by
  decide +kernel
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 11343844677
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3c3ccccf3c3bf0ef0cbc0e0c3b033
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 10262244677
noncomputable def c4136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc830e03c7c3200c0c3c3cf3f32
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  decide +kernel
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 10265460677
noncomputable def c4137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0ff030f0f3c3cc3f3000c0c30f0c0cf0
noncomputable def c4137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f10fc73f10cc733100c703130c40f1
noncomputable def c4137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4137tll c4137tlr
noncomputable def c4137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccd0f373cd3c340cd303430dcc370cd
noncomputable def c4137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcceff38ccf0c3b30ef3cbff2f03bf0e
noncomputable def c4137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4137trl c4137trr
noncomputable def c4137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c4137tl c4137tr
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4137t⟩
theorem c4137tll_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tll.values = true := by
  decide +kernel
theorem c4137tlr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tlr.values = true := by
  decide +kernel
theorem c4137tl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4137tll c4137tlr (by decide +kernel) c4137tll_closed c4137tlr_closed
theorem c4137trl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137trl.values = true := by
  decide +kernel
theorem c4137trr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137trr.values = true := by
  decide +kernel
theorem c4137tr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4137trl c4137trr (by decide +kernel) c4137trl_closed c4137trr_closed
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c4137tl c4137tr (by decide +kernel) c4137tl_closed c4137tr_closed
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 10265468677
noncomputable def c4138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30e333fff2fccbcf200380cd00c40f130f003030c0f303cf3c32
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  decide +kernel
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 10265492677
noncomputable def c4139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30e333fcf2f0cbf32ffc80f13cf00313cc003030c033030f00cd
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  decide +kernel
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 10265500677
noncomputable def c4140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cf000c0c303cc0ff0
noncomputable def c4140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffc830e333ff3203343cdf0cbcf2
noncomputable def c4140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4140tl c4140tr
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4140t⟩
theorem c4140tl_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tl.values = true := by
  decide +kernel
theorem c4140tr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tr.values = true := by
  decide +kernel
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4140tl c4140tr (by decide +kernel) c4140tl_closed c4140tr_closed
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 10265532677
noncomputable def c4141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c38ccff3cbc32fccbff203c4f3c00c4f3000c0c3030f00fd
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  decide +kernel
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 10265540677
noncomputable def c4142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c4142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f1f3c7ff1f0c4f31fff003130c7f31
noncomputable def c4142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4142tll c4142tlr
noncomputable def c4142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8ffdfff7c3203f4cfdf0f4f3dfcf7cfd
noncomputable def c4142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffc3bccef03830e3c3bfce
noncomputable def c4142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4142trl c4142trr
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4142t⟩
theorem c4142tll_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tll.values = true := by
  decide +kernel
theorem c4142tlr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tlr.values = true := by
  decide +kernel
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4142tll c4142tlr (by decide +kernel) c4142tll_closed c4142tlr_closed
theorem c4142trl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142trl.values = true := by
  decide +kernel
theorem c4142trr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142trr.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4142trl c4142trr (by decide +kernel) c4142trl_closed c4142trr_closed
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 10265556677
noncomputable def c4143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f103f4c3c00c0c303cc0f3c
noncomputable def c4143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333c30ef3cbff20038c0f
noncomputable def c4143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4143tl c4143tr
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143tl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tl.values = true := by
  decide +kernel
theorem c4143tr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tr.values = true := by
  decide +kernel
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4143tl c4143tr (by decide +kernel) c4143tl_closed c4143tr_closed
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 10265572677
noncomputable def c4144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d00c4cfc3ff00f13cf03f030f0f3000c0c3003c00fc
noncomputable def c4144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff338f0efc3bfcef03bff2303bf3203f7c32f3c830e
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4144t⟩
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tl.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tr.values = true := by
  decide +kernel
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 10265580677
noncomputable def c4145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d00c40f10fc4f3c33f0f3000c0c3030f0ffc
noncomputable def c4145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff0ef33bfceffcbc0ef0cbf32f3c830e
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4145t⟩
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  decide +kernel
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 10652644677
noncomputable def c4146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80c3f0c80f100c8c3c00c03303cf3f32
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4146t⟩
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  decide +kernel
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 11292644677
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380f30c38f0e0038c0ef03bf0e
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 11356644677
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c83f100cbc3233f0ffc00c0c3c3cf00f1
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380f30c38f0e0038c0ef03bf0e
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 10655844677
noncomputable def c4149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc830e000fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4149t⟩
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  decide +kernel
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 11295844677
noncomputable def c4150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c033303cf0ffc3bcce003bc0e0c3bfce
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4150t⟩
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  decide +kernel
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 11359844677
noncomputable def c4151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc830e00cfc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4151t⟩
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  decide +kernel
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 10278260677
noncomputable def c4152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8ccf03343cdf0c803103c4cf000c0c3030f000d
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4152t⟩
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152t.values = true := by
  decide +kernel
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 10278268677
noncomputable def c4153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c833e03f80f100c0cf030f03cd
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4153t⟩
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  decide +kernel
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 10278292677
noncomputable def c4154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cf8ccff3cbc32fccbff203c4c3c3cf0cf000c03303fc03cd
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4154t⟩
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  decide +kernel
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 10278300677
noncomputable def c4155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3cdf0c833e30f033100c0cf03fc00f1
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  decide +kernel
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 10278332677
noncomputable def c4156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cfcf3f00f1f3c0c3c00c3c3033c3c3c
noncomputable def c4156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf3efcf8ccff0cbc3e0ff4ffdfff433e
noncomputable def c4156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4156tl c4156tr
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4156t⟩
theorem c4156tl_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tl.values = true := by
  decide +kernel
theorem c4156tr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tr.values = true := by
  decide +kernel
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4156tl c4156tr (by decide +kernel) c4156tl_closed c4156tr_closed
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 10278340677
noncomputable def c4157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c3c
noncomputable def c4157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333fc320ff4ffdfff433e
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4157t⟩
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tl.values = true := by
  decide +kernel
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tr.values = true := by
  decide +kernel
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 10278348677
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c3c00c0cf0f3c3c3c
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333ff3ef0c833e3cf8cfe
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 10278356677
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc320cf80f100c0cf030f03fd
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 10278372677
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c43fc33f3cfc3ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccff3fbf3e33f8ffe0cfbc32f0f8ffdf3f43fdfff4f3e
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 10278380677
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcfe3cfbf3efffbc32f0f8ffdf3f43fdfff433e
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 10281444677
noncomputable def c4162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0cf8f3efcf8cf1f3c7c3c00c0c3c03c7c32
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4162t⟩
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  decide +kernel
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 10668644677
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f3c00c033030f00f1
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c33ef3c8ff2ffc80c3
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 11308644677
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83320fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3ff3ef3f833effcbc3e3cfbffe
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 11372644677
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf23fcbf32f0c833233c8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fcfefff8f3ef0f833efcf80f3
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 10671844677
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc320ccbf320cf0f3c00c033030f00f1
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3f0cccf0f3c0c33fcbff20cf8cc3
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 10991844677
noncomputable def c4167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf8cf3f3cfc320cfbc3c00c0c3c03c4f3e
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4167t⟩
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  decide +kernel
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 11311844677
noncomputable def c4168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbffc03c7c32f3f03fc00c0c3c33f0ffc
noncomputable def c4168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3f03cccff3fbc333cfbf3e33f8cf3
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4168t⟩
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tl.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tr.values = true := by
  decide +kernel
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 10294244677
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4f3c00c00f030f0cfc
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333c33ef3cbff2f0fbf3e
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 10297444677
noncomputable def c4170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc833e03c7c3200c0c3c3cf3f32
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  decide +kernel
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 10684644677
noncomputable def c4171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbcf2ffc83c3fcc80f1f0c8c3c00c03303cf00f2
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4171t⟩
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  decide +kernel
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 11324644677
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf20fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ffbffe0fcccfef3f833effcbc3efcf83fe
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 11388644677
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0cbf3203c8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cffefff83f333fbcfef0f833efcf83fe
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 10687844677
noncomputable def c4174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff2030c0f1f0c8c3c00c03303cf3f32
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4174t⟩
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174t.values = true := by
  decide +kernel
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 11327844677
noncomputable def c4175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c4175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  decide +kernel
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 11391844677
noncomputable def c4176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3203c43f1f0c8cfc00c0c3c3cf0ffc
noncomputable def c4176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c4176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4176tl c4176tr
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4176t⟩
theorem c4176tl_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tl.values = true := by
  decide +kernel
theorem c4176tr_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tr.values = true := by
  decide +kernel
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4176tl c4176tr (by decide +kernel) c4176tl_closed c4176tr_closed
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 11587044677
noncomputable def c4177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c003f3cbff20c3c0f1f0c8c3c00c03303cf3f32
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4177t⟩
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177t.values = true := by
  decide +kernel
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 11651060677
noncomputable def c4178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c30cf3c0c800cd00f340c03003c4003100cc430f0000c030300c0f0000d
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4178t⟩
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 2) c4178t.values = true := by
  decide +kernel
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 11651076677
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c30cf0300c030300c3c00f100f34303c000c030f000cc4f032
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 2) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 11651092677
noncomputable def c4180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00313cc0cf000c0c300cc0ff0
noncomputable def c4180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0030c3cccffccbcf203343cdf0cbff2
noncomputable def c4180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4180tl c4180tr
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4180t⟩
theorem c4180tl_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tl.values = true := by
  decide +kernel
theorem c4180tr_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tr.values = true := by
  decide +kernel
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4180tl c4180tr (by decide +kernel) c4180tl_closed c4180tr_closed
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 11651100677
noncomputable def c4181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf000c30f333fcf20f37c32fccbff2
noncomputable def c4181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4181tl c4181tr
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4181t⟩
theorem c4181tl_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181tl.values = true := by
  decide +kernel
theorem c4181tr_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181tr.values = true := by
  decide +kernel
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4181tl c4181tr (by decide +kernel) c4181tl_closed c4181tr_closed
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 11651108677
noncomputable def c4182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d00c433103c4ff030f0f3000c0c3033c0f3c
noncomputable def c4182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff32f3cbc320f340320ccbff2
noncomputable def c4182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4182tl c4182tr
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4182t⟩
theorem c4182tl_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182tl.values = true := by
  decide +kernel
theorem c4182tr_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182tr.values = true := by
  decide +kernel
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4182tl c4182tr (by decide +kernel) c4182tl_closed c4182tr_closed
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 11651140677
noncomputable def c4183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f40331003c4303c000c3f0300c3c3f031
noncomputable def c4183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c0c0300c3c03fd0c3f4f0fdfc3f4f032
noncomputable def c4183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c4183tl c4183tr
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4183t⟩
theorem c4183tl_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tl.values = true := by
  decide +kernel
theorem c4183tr_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tr.values = true := by
  decide +kernel
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c4183tl c4183tr (by decide +kernel) c4183tl_closed c4183tr_closed
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 11651156677
noncomputable def c4184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fffc8003f0cbf32f3c800f
noncomputable def c4184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4184tl c4184tr
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4184t⟩
theorem c4184tl_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tl.values = true := by
  decide +kernel
theorem c4184tr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tr.values = true := by
  decide +kernel
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4184tl c4184tr (by decide +kernel) c4184tl_closed c4184tr_closed
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 11651188677
noncomputable def c4185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccf0fcbff2f0cbf32f3c8003
noncomputable def c4185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4185tl c4185tr
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4185t⟩
theorem c4185tl_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tl.values = true := by
  decide +kernel
theorem c4185tr_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tr.values = true := by
  decide +kernel
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4185tl c4185tr (by decide +kernel) c4185tl_closed c4185tr_closed
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 11651196677
noncomputable def c4186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccff3cbff20ff7c32fcc8003
noncomputable def c4186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4186tl c4186tr
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4186t⟩
theorem c4186tl_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tl.values = true := by
  decide +kernel
theorem c4186tr_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tr.values = true := by
  decide +kernel
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4186tl c4186tr (by decide +kernel) c4186tl_closed c4186tr_closed
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 11721444677
noncomputable def c4187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0c030330c030f3c0c80332000c0303c003c4030e
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4187t⟩
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 2) c4187t.values = true := by
  decide +kernel
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 11734244677
noncomputable def c4188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80f100c0c3c3cf0032
noncomputable def c4188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc800e0c380c3
noncomputable def c4188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4188tl c4188tr
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4188t⟩
theorem c4188tl_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tl.values = true := by
  decide +kernel
theorem c4188tr_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tr.values = true := by
  decide +kernel
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4188tl c4188tr (by decide +kernel) c4188tl_closed c4188tr_closed
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 11766244677
noncomputable def c4189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320fc4032f0c8cfc3ff0c3c00c00f03cf00f1
noncomputable def c4189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff3ef3fbc3effc803e0cfbffe
noncomputable def c4189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4189tl c4189tr
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4189t⟩
theorem c4189tl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tl.values = true := by
  decide +kernel
theorem c4189tr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tr.values = true := by
  decide +kernel
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4189tl c4189tr (by decide +kernel) c4189tl_closed c4189tr_closed
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 11769444677
noncomputable def c4190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80f100c0c3c3cf0032
noncomputable def c4190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc803e0cf80c3
noncomputable def c4190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4190tl c4190tr
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4190t⟩
theorem c4190tl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tl.values = true := by
  decide +kernel
theorem c4190tr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tr.values = true := by
  decide +kernel
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4190tl c4190tr (by decide +kernel) c4190tl_closed c4190tr_closed
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 11907044677
noncomputable def c4191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80030c3fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4191t⟩
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191t.values = true := by
  decide +kernel
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 11971052677
noncomputable def c4192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3200c40f10334c3c0cf0f3000c0c3000f0f3c
noncomputable def c4192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333fff2000fcf2fcc8cf23fc8303
noncomputable def c4192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4192tl c4192tr
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4192t⟩
theorem c4192tl_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tl.values = true := by
  decide +kernel
theorem c4192tr_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tr.values = true := by
  decide +kernel
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4192tl c4192tr (by decide +kernel) c4192tl_closed c4192tr_closed
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 11971060677
noncomputable def c4193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6520000183410600038150000e920a060ca00002810000000ca060c8000060d64180000a040029dd2ba08336001f2e19428000180000000006020c28000180000a00016329060000281
noncomputable def c4193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ba45c002800772f01560000e0990600f986da41803e61b40001dd24038320001d99410600eedc9002077499740003a57815a418000e0560ca00038156418000287410600f986d
noncomputable def c4193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719597545493) c4193tl c4193tr
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba403b80038000), (unpackWindows 9 3 5 0x419465210640008520c641808300028000), c4193t⟩
theorem c4193tl_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tl.values = true := by
  decide +kernel
theorem c4193tr_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tr.values = true := by
  decide +kernel
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719597545493) c4193tl c4193tr (by decide +kernel) c4193tl_closed c4193tr_closed
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 11971092677
noncomputable def c4194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c00c4f3000c0c300cc0c3c
noncomputable def c4194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fff2f0cbf32f3c8003
noncomputable def c4194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4194tl c4194tr
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4194t⟩
theorem c4194tl_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tl.values = true := by
  decide +kernel
theorem c4194tr_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tr.values = true := by
  decide +kernel
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4194tl c4194tr (by decide +kernel) c4194tl_closed c4194tr_closed
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 11971108677
noncomputable def c4195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c30c3cccff3cbff2f0c8332fcc8003
noncomputable def c4195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4195tl c4195tr
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4195t⟩
theorem c4195tl_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tl.values = true := by
  decide +kernel
theorem c4195tr_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tr.values = true := by
  decide +kernel
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4195tl c4195tr (by decide +kernel) c4195tl_closed c4195tr_closed
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 11971132677
noncomputable def c4196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf2000c0fd00c40f130f003030c0f303cf3c32
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4196t⟩
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196t.values = true := by
  decide +kernel
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 11971140677
noncomputable def c4197tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6d620001a3411680038950000e920a062da80002810000000ca062d8800068d6c5a0000a040029dd2ba08b76001f2e1b528000180000000006022d28000180000a0001632b168000281
noncomputable def c4197tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ba45c002800772f01560000e09b1680f98edac5a03e63b40001dd24038b62001db9411680eedc900227749b740003a57895ac5a000e2562da80038956c5a0002a7411680f98ed
noncomputable def c4197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861465684117) c4197tl c4197tr
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba403b80038000), (unpackWindows 9 3 5 0x45b56d6316c4008d62d6c5a08b40028000), c4197t⟩
theorem c4197tl_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tl.values = true := by
  decide +kernel
theorem c4197tr_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tr.values = true := by
  decide +kernel
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861465684117) c4197tl c4197tr (by decide +kernel) c4197tl_closed c4197tr_closed
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 11971188677
noncomputable def c4198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccf0fcbff2f0cbf32f3c8003
noncomputable def c4198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4198tl c4198tr
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4198t⟩
theorem c4198tl_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tl.values = true := by
  decide +kernel
theorem c4198tr_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tr.values = true := by
  decide +kernel
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4198tl c4198tr (by decide +kernel) c4198tl_closed c4198tr_closed
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 12035044677
noncomputable def c4199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf000fcf2ffc80c30cc8032f0c8f3c00c0c3c03c7f32
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4199t⟩
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199t.values = true := by
  decide +kernel
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
noncomputable def c4200M : Machine 4 := unpackMachine4 12227060677
noncomputable def c4200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf032030cc030f003c4030d000c033300c0f00ccd
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4200t⟩
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200t.values = true := by
  decide +kernel
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 12227092677
noncomputable def c4201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf200cc0cd3cf00f13cc003030c033030f3c32
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4201t⟩
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201t.values = true := by
  decide +kernel
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 12227108677
noncomputable def c4202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10334c3c00c0c303cc0f3c
noncomputable def c4202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c4202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4202tl c4202tr
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4202t⟩
theorem c4202tl_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tl.values = true := by
  decide +kernel
theorem c4202tr_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tr.values = true := by
  decide +kernel
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4202tl c4202tr (by decide +kernel) c4202tl_closed c4202tr_closed
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 12227132677
noncomputable def c4203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccfffcbf32f3c803303f4f3c03c4f3000c0c3030f3c32
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4203t⟩
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203t.values = true := by
  decide +kernel
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 12227140677
noncomputable def c4204tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e953b422dfba54ed08b7e774bb422df80eeec8db7e03bbb236df9dd2ed08b7e001fae22df8000b9cdb7e0002e71b928000180000000006022d28000180000a000163000480eeec8
noncomputable def c4204tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b98800068d6c5a000e2540000003281cc5a0000a062dc80002818b620001a362dfd294ed0db7f4a53b436dfca94ed000132a53b422dfca94ed000134a53b41b168000281
noncomputable def c4204tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770908233424) c4204tlll c4204tllr
noncomputable def c4204tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b6ba54fd16c5b2a53f441b69dd2fd16c5a03bbf25b169dd2fd16c5ae953f44000529dda56c5a001fee40001dddda58b72000e255b168000c9d00012a776941b68007fb9
noncomputable def c4204tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d8ca946f5db632a51bd76d8ba546f5db627749bd62d8ba546f50036e951bd76d880ee6f5003603b9bd62d880076f56c5b4a53f441b6d294fd18b6203b9bd62d89dd26f5
noncomputable def c4204tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117787152337) c4204tlrl c4204tlrr
noncomputable def c4204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510733125781) c4204tll c4204tlr
noncomputable def c4204trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b16ca9d8fdcc5b2a763f7316ba5d8fd06da77763f5b16ba5d8fd06dae9763f731680fd8fd6c5a77763f400dd2946f58b634a51bd76d8d2946f56c5a03f63f73169ddd8fd
noncomputable def c4204trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36d89dd2a376e62774a8dc002800772f00014a5120c00000ee9178b62774a8ddbfb80003820000774920c1b6d29d8fd6c5b4a763f7316d29d8fd01560000e080004a94483
noncomputable def c4204trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117787187453) c4204trll c4204trlr
noncomputable def c4204trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dcba54a476c5b4a5291f316ba54a4700374a528ddb16ba54a4706dae95291e2d8d294a37db634a528ddb98ca94a378b632a528df6d8ca94a3700372a528ddb98d294a37
noncomputable def c4204trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x331680ee97f06da03ba5fc0005294a6fcc5b4a5299c0003a54a6f6c5a03ba5fdb16ca94a67cc5b2a5299e2df800775f06db4a5291e2dcd294a47db7e001dd7db16d294a67
noncomputable def c4204trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510819703367) c4204trrl c4204trrr
noncomputable def c4204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3655150135) c4204trl c4204trr
noncomputable def c4204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3702081269) c4204tl c4204tr
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5254a3a543ba403b80038000), (unpackWindows 12 3 5 0xdb7f16fc00dc5b96e63b6c62d8836dcc5ad8b40028000), c4204t⟩
theorem c4204tlll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlll.values = true := by
  decide +kernel
theorem c4204tllr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tllr.values = true := by
  decide +kernel
theorem c4204tll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770908233424) c4204tlll c4204tllr (by decide +kernel) c4204tlll_closed c4204tllr_closed
theorem c4204tlrl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlrl.values = true := by
  decide +kernel
theorem c4204tlrr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlrr.values = true := by
  decide +kernel
theorem c4204tlr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117787152337) c4204tlrl c4204tlrr (by decide +kernel) c4204tlrl_closed c4204tlrr_closed
theorem c4204tl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510733125781) c4204tll c4204tlr (by decide +kernel) c4204tll_closed c4204tlr_closed
theorem c4204trll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trll.values = true := by
  decide +kernel
theorem c4204trlr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trlr.values = true := by
  decide +kernel
theorem c4204trl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117787187453) c4204trll c4204trlr (by decide +kernel) c4204trll_closed c4204trlr_closed
theorem c4204trrl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trrl.values = true := by
  decide +kernel
theorem c4204trrr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trrr.values = true := by
  decide +kernel
theorem c4204trr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510819703367) c4204trrl c4204trrr (by decide +kernel) c4204trrl_closed c4204trrr_closed
theorem c4204tr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3655150135) c4204trl c4204trr (by decide +kernel) c4204trl_closed c4204trr_closed
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3702081269) c4204tl c4204tr (by decide +kernel) c4204tl_closed c4204tr_closed
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 12291060677
noncomputable def c4205tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c43331cccc7f0f0000c030303c3c0303c
noncomputable def c4205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337000d003c700f10003400cd
noncomputable def c4205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c4205tll c4205tlr
noncomputable def c4205trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c30cccc33f30ccf032ccf34f3cdfcf340c33
noncomputable def c4205trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc30f0c33f030f3f0cffc3300c3cc30f
noncomputable def c4205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c4205trl c4205trr
noncomputable def c4205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c4205tl c4205tr
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4205t⟩
theorem c4205tll_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tll.values = true := by
  decide +kernel
theorem c4205tlr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tlr.values = true := by
  decide +kernel
theorem c4205tl_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c4205tll c4205tlr (by decide +kernel) c4205tll_closed c4205tlr_closed
theorem c4205trl_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205trl.values = true := by
  decide +kernel
theorem c4205trr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205trr.values = true := by
  decide +kernel
theorem c4205tr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c4205trl c4205trr (by decide +kernel) c4205trl_closed c4205trr_closed
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c4205tl c4205tr (by decide +kernel) c4205tl_closed c4205tr_closed
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 12291076677
noncomputable def c4206tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9ecb18de04d7ae963782b5eba58de0ad7a774b78009e9dd2de04d7a774b78009eba58de04d7a03bb72009e8007db8ad7a001f6e135e8000b9c00000000600002800058cad7a0002e72b5e80eedc8
noncomputable def c4206tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5aba58eb1026ae963ac535aba58eb14d6a774bac6b5a80eeeb1026a774bac6b5a9dd2eb1ad6a001fac40000003281026a001fac535ee318de0ad7b2c6378009ee318de0ad7b8c6378135a80eeeb1
noncomputable def c4206tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1331115953632) c4206tlll c4206tllr
noncomputable def c4206tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5a9ddb875026a776e1d535a9ddb8754d6a03ee1d4004e318ee1001203ee1d6b5a80fb8750012e963b86b5ae318eb1001203bbb2409ae318eb14d6b2c63ac6b5acb18eb14d6b8c63ac4004cb18ee1
noncomputable def c4206tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf6e0000e080001dd2483ad6b8c6e1d409ae31b8754d6b8c6e1d40558000382ad6b2c6e1d409acb1b8754d6b2c6e1d6b5aba5b875026ae96e1d535aba5b87500132c6e1d4004e31b875
noncomputable def c4206tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1269151861) c4206tlrl c4206tlrr
noncomputable def c4206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41552023217) c4206tll c4206tlr
noncomputable def c4206trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x135aba4cac30012e932b0c09aba4cac34d6a7732b0eb5a80ecac3026a7732b0eb5a9dccac3001203b2b0c0006318c27000a001dcbc0003a58c2700018c6120c00000ee91700012c6309d35a80ecac3
noncomputable def c4206trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e96315c09aba58c574d6a774b15c0049dd2c57026a774b15eb5a9dd2c574d6b8c32b0c004e30cac3026b8c32b0d35acb0cac300132c32b0c09acb0cac3ad6b2c32b0eb5ae30cac3
noncomputable def c4206trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979292039875) c4206trll c4206trlr
noncomputable def c4206trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5800ee66fad60001d9bd35800ee66fad7a001dd7eb5ae318c574d7a001dd7c098000766f026b8c6315eb5acb18c5700138c6315c09acb18c57ad6ae96315c004cb18c574d6b2c6315d35ae318c57
noncomputable def c4206trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d6a03ba5deb5a80ee977ad618c619bc098631866f4d618c619bc09a80ee9774d612c619beb583a5866f02612c619bc0983a5866f4d6077499beb581dd266f4d60e9619beb584b1866f
noncomputable def c4206trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40833459823) c4206trrl c4206trrr
noncomputable def c4206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330024647767) c4206trl c4206trr
noncomputable def c4206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78742659) c4206tl c4206tr
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x18c6258c3a583ba403b80038000), (unpackWindows 8 3 5 0xad7a9af6b5aa6b5026a00240028000), c4206t⟩
theorem c4206tlll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlll.values = true := by
  decide +kernel
theorem c4206tllr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tllr.values = true := by
  decide +kernel
theorem c4206tll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1331115953632) c4206tlll c4206tllr (by decide +kernel) c4206tlll_closed c4206tllr_closed
theorem c4206tlrl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlrl.values = true := by
  decide +kernel
theorem c4206tlrr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlrr.values = true := by
  decide +kernel
theorem c4206tlr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1269151861) c4206tlrl c4206tlrr (by decide +kernel) c4206tlrl_closed c4206tlrr_closed
theorem c4206tl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41552023217) c4206tll c4206tlr (by decide +kernel) c4206tll_closed c4206tlr_closed
theorem c4206trll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trll.values = true := by
  decide +kernel
theorem c4206trlr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trlr.values = true := by
  decide +kernel
theorem c4206trl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979292039875) c4206trll c4206trlr (by decide +kernel) c4206trll_closed c4206trlr_closed
theorem c4206trrl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trrl.values = true := by
  decide +kernel
theorem c4206trrr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trrr.values = true := by
  decide +kernel
theorem c4206trr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40833459823) c4206trrl c4206trrr (by decide +kernel) c4206trrl_closed c4206trrr_closed
theorem c4206tr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330024647767) c4206trl c4206trr (by decide +kernel) c4206trl_closed c4206trr_closed
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78742659) c4206tl c4206tr (by decide +kernel) c4206tl_closed c4206tr_closed
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 12291100677
noncomputable def c4207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313cf3ff030f0031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c4207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf00cfcf2ffc830ff0c83cd3f340cd03c430d3337f32
noncomputable def c4207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4207tl c4207tr
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4207t⟩
theorem c4207tl_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tl.values = true := by
  decide +kernel
theorem c4207tr_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tr.values = true := by
  decide +kernel
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4207tl c4207tr (by decide +kernel) c4207tl_closed c4207tr_closed
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 12291116677
noncomputable def c4208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c4208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcf23f37c32fccbff2
noncomputable def c4208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4208tl c4208tr
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4208t⟩
theorem c4208tl_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tl.values = true := by
  decide +kernel
theorem c4208tr_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tr.values = true := by
  decide +kernel
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4208tl c4208tr (by decide +kernel) c4208tl_closed c4208tr_closed
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 12291140677
noncomputable def c4209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf030cc030f0cff4f0fdfc3f4f032003c7f0310ccc4f0f0000c3f0300c0f3f03d
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4209t⟩
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 2) c4209t.values = true := by
  decide +kernel
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 12291156677
noncomputable def c4210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdf0c80f130c4f3133f7ff030f3f3000c3c30f3c0f3c
noncomputable def c4210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3cbff2003c30f
noncomputable def c4210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4210tl c4210tr
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4210t⟩
theorem c4210tl_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tl.values = true := by
  decide +kernel
theorem c4210tr_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tr.values = true := by
  decide +kernel
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4210tl c4210tr (by decide +kernel) c4210tl_closed c4210tr_closed
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 12550244677
noncomputable def c4211tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c4211tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f0c03cf00f0303cf0fc0cff0333c3ccf030fc3cff0
noncomputable def c4211tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c4211tllll c4211tlllr
noncomputable def c4211tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3cf3cf3c33c3ccf3f33c3f0f3fc3c330f3cc3c0f0f0c33c
noncomputable def c4211tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f0f0fcfc3f00cfcf03f030fcffcf000fc303f330fc
noncomputable def c4211tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c4211tllrl c4211tllrr
noncomputable def c4211tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c4211tlll c4211tllr
noncomputable def c4211tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc3fff0f3fcfcff0cffcff3f0c3fc0f3f33cfc3f3f3c3fc
noncomputable def c4211tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc73cf13f3c7fcf13c3c7f0f1003c430f1cc3c43cf1
noncomputable def c4211tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c4211tlrll c4211tlrlr
noncomputable def c4211tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032cf0cbfff1cc0c8f0320ffc73ff1ccfc4f3f1fcfc4fff1
noncomputable def c4211tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cbff32cc3cbf0f2fcccb3f32ff0cb33323ccc8ff32
noncomputable def c4211tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4211tlrrl c4211tlrrr
noncomputable def c4211tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4211tlrl c4211tlrr
noncomputable def c4211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c4211tll c4211tlr
noncomputable def c4211trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0e3f038f00efc0383c0efffc8300eccfcbf3f2cffcb300e
noncomputable def c4211trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc338ff0effc3b30cefcc383f0e0cc3b330e3cc3b3f0e
noncomputable def c4211trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c4211trlll c4211trllr
noncomputable def c4211trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f033030cc3033cc0ccf033cff3bffceff33b33cefcf380033
noncomputable def c4211trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccff3330fccf3f330cccf3333cf0ccfc33ff0ccf333
noncomputable def c4211trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c4211trlrl c4211trlrr
noncomputable def c4211trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c4211trll c4211trlr
noncomputable def c4211trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0f0f03ff00f0303ccc0f0c03f300f0003cc00ff003cf00f
noncomputable def c4211trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f330f3cc3ff30f30c3fc30f3f03ffc0f00c3c330f
noncomputable def c4211trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c4211trrll c4211trrlr
noncomputable def c4211trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccf0f33cf0cffc33ccccff033c30cf3fc3fff0f3033f30cf
noncomputable def c4211trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ccfcff3f3cffcff0f3cf3cf3f33ffccf30f3ff3cf
noncomputable def c4211trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212175) c4211trrrl c4211trrrr
noncomputable def c4211trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c4211trrl c4211trrr
noncomputable def c4211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c4211trl c4211trr
noncomputable def c4211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c4211tl c4211tr
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c4211t⟩
theorem c4211tllll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllll.values = true := by
  decide +kernel
theorem c4211tlllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlllr.values = true := by
  decide +kernel
theorem c4211tlll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c4211tllll c4211tlllr (by decide +kernel) c4211tllll_closed c4211tlllr_closed
theorem c4211tllrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllrl.values = true := by
  decide +kernel
theorem c4211tllrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllrr.values = true := by
  decide +kernel
theorem c4211tllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c4211tllrl c4211tllrr (by decide +kernel) c4211tllrl_closed c4211tllrr_closed
theorem c4211tll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c4211tlll c4211tllr (by decide +kernel) c4211tlll_closed c4211tllr_closed
theorem c4211tlrll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrll.values = true := by
  decide +kernel
theorem c4211tlrlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrlr.values = true := by
  decide +kernel
theorem c4211tlrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c4211tlrll c4211tlrlr (by decide +kernel) c4211tlrll_closed c4211tlrlr_closed
theorem c4211tlrrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrrl.values = true := by
  decide +kernel
theorem c4211tlrrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrrr.values = true := by
  decide +kernel
theorem c4211tlrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4211tlrrl c4211tlrrr (by decide +kernel) c4211tlrrl_closed c4211tlrrr_closed
theorem c4211tlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4211tlrl c4211tlrr (by decide +kernel) c4211tlrl_closed c4211tlrr_closed
theorem c4211tl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c4211tll c4211tlr (by decide +kernel) c4211tll_closed c4211tlr_closed
theorem c4211trlll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlll.values = true := by
  decide +kernel
theorem c4211trllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trllr.values = true := by
  decide +kernel
theorem c4211trll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c4211trlll c4211trllr (by decide +kernel) c4211trlll_closed c4211trllr_closed
theorem c4211trlrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlrl.values = true := by
  decide +kernel
theorem c4211trlrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlrr.values = true := by
  decide +kernel
theorem c4211trlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c4211trlrl c4211trlrr (by decide +kernel) c4211trlrl_closed c4211trlrr_closed
theorem c4211trl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c4211trll c4211trlr (by decide +kernel) c4211trll_closed c4211trlr_closed
theorem c4211trrll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrll.values = true := by
  decide +kernel
theorem c4211trrlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrlr.values = true := by
  decide +kernel
theorem c4211trrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c4211trrll c4211trrlr (by decide +kernel) c4211trrll_closed c4211trrlr_closed
theorem c4211trrrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrrl.values = true := by
  decide +kernel
theorem c4211trrrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrrr.values = true := by
  decide +kernel
theorem c4211trrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212175) c4211trrrl c4211trrrr (by decide +kernel) c4211trrrl_closed c4211trrrr_closed
theorem c4211trr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c4211trrl c4211trrr (by decide +kernel) c4211trrl_closed c4211trrr_closed
theorem c4211tr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c4211trl c4211trr (by decide +kernel) c4211trl_closed c4211trr_closed
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c4211tl c4211tr (by decide +kernel) c4211tl_closed c4211tr_closed
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 12566244677
noncomputable def c4212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcceffcbc0efc3bfce
noncomputable def c4212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4212tl c4212tr
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4212t⟩
theorem c4212tl_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212tl.values = true := by
  decide +kernel
theorem c4212tr_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212tr.values = true := by
  decide +kernel
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4212tl c4212tr (by decide +kernel) c4212tl_closed c4212tr_closed
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 12572644677
noncomputable def c4213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803203c43f1f0c8f3c33f03f000c00f030f0ffc
noncomputable def c4213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c4213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4213tl c4213tr
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4213t⟩
theorem c4213tl_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213tl.values = true := by
  decide +kernel
theorem c4213tr_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213tr.values = true := by
  decide +kernel
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4213tl c4213tr (by decide +kernel) c4213tl_closed c4213tr_closed
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 12575844677
noncomputable def c4214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fff38033f03bf0ef33800f
noncomputable def c4214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4214tl c4214tr
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4214t⟩
theorem c4214tl_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tl.values = true := by
  decide +kernel
theorem c4214tr_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tr.values = true := by
  decide +kernel
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4214tl c4214tr (by decide +kernel) c4214tl_closed c4214tr_closed
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 12588644677
noncomputable def c4215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0fbf320fc7c32f3c8cfc3ff0c3c00c00f03cf00f1
noncomputable def c4215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3fbffe003c30f
noncomputable def c4215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4215tl c4215tr
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4215t⟩
theorem c4215tl_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tl.values = true := by
  decide +kernel
theorem c4215tr_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tr.values = true := by
  decide +kernel
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4215tl c4215tr (by decide +kernel) c4215tl_closed c4215tr_closed
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 12591844677
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbff2f0fbf320fc7c32f3cbffcf3f0ffc3cf003003c0c3c33f00f1
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0fffcc00ffccfffe00cfc33f3cfc0f
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 12598244677
noncomputable def c4217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c4217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4217tl c4217tr
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4217t⟩
theorem c4217tl_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tl.values = true := by
  decide +kernel
theorem c4217tr_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tr.values = true := by
  decide +kernel
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4217tl c4217tr (by decide +kernel) c4217tl_closed c4217tr_closed
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 12604644677
noncomputable def c4218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3203c43f1fcc8f3c33f03f000c00f030f0ffc
noncomputable def c4218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc3f30c3c3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c4218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4218tl c4218tr
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4218t⟩
theorem c4218tl_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tl.values = true := by
  decide +kernel
theorem c4218tr_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tr.values = true := by
  decide +kernel
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4218tl c4218tr (by decide +kernel) c4218tl_closed c4218tr_closed
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 12607844677
noncomputable def c4219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c4219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4219tl c4219tr
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4219t⟩
theorem c4219tl_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tl.values = true := by
  decide +kernel
theorem c4219tr_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tr.values = true := by
  decide +kernel
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4219tl c4219tr (by decide +kernel) c4219tl_closed c4219tr_closed
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 12611044677
noncomputable def c4220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80330c3fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4220t⟩
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  decide +kernel
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 12675044677
noncomputable def c4221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf00cc3f2ffc83f303cbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4221t⟩
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  decide +kernel
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 15939068677
noncomputable def c4222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33fc33f330fcc33cff032f3c7c0d03c403030f3c3c33c7c32
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4222t⟩
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222t.values = true := by
  decide +kernel
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 15875076677
noncomputable def c4223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32c00c0ff3037c0d00c0c3c03c4c32
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4223t⟩
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  decide +kernel
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 16387076677
noncomputable def c4224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4c0df034c3c00c0cf0f3c00f1
noncomputable def c4224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff0333f37fcdf0c80ff
noncomputable def c4224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4224tl c4224tr
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4224t⟩
theorem c4224tl_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tl.values = true := by
  decide +kernel
theorem c4224tr_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tr.values = true := by
  decide +kernel
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4224tl c4224tr (by decide +kernel) c4224tl_closed c4224tr_closed
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 16515076677
noncomputable def c4225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd30c40f100c3c3030f30f1
noncomputable def c4225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff3cb033c0ffcff
noncomputable def c4225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4225tl c4225tr
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4225t⟩
theorem c4225tl_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tl.values = true := by
  decide +kernel
theorem c4225tr_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tr.values = true := by
  decide +kernel
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4225tl c4225tr (by decide +kernel) c4225tl_closed c4225tr_closed
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
