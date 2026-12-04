import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3123M : Machine 4 := unpackMachine4 17711045537
noncomputable def c3123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3123t⟩
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  decide +kernel
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 17711365537
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 17711685537
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 17711845537
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff3ffbffef0f8cfef3fbc33
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 18988805537
noncomputable def c3127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe30f8cfef0cc0f13ff3ffcf3f00300fc0cfc0ff03f1
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3127t⟩
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  decide +kernel
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 21548805537
noncomputable def c3128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff0c3e
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3128t⟩
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  decide +kernel
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 22828869537
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc4ccd3f343fc00c03f033f00f1
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333f8ffef0ccff3
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 24108805537
noncomputable def c3130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3333f8ffef0fc0f10fc4cfc00c03f00ff0c3e
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3130t⟩
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  decide +kernel
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 25388805537
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f130f83fc00c03f033f00f1
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 1068981557
noncomputable def c3132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f3f003100c303033f00f1
noncomputable def c3132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333008c3ef0f8fcdc3343cdcf37fcd
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3132t⟩
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tl.values = true := by
  decide +kernel
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132tr.values = true := by
  decide +kernel
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 1) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 1069141557
noncomputable def c3133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cf3cd03343cd30080f1c3c403100c0cfcc0c400d
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3133t⟩
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 1) c3133t.values = true := by
  decide +kernel
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 1069301557
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33c00b3cd0008c0203370f1003403100c0cfc03c43cd
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 1) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 1069461557
noncomputable def c3135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc330f34c0230f80f10034cfc00c0cf000c40cd
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  decide +kernel
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 1069781557
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cc0cd0f34c0200c40f100c003c33f000d
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 1069941557
noncomputable def c3137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd3008c3e03c400d00c0cfc00c40cd
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3137t⟩
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  decide +kernel
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 1070581557
noncomputable def c3138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330c8c3e0f340cd33373cd00340f1c3c4cfc00c3c3000c700d
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3138t⟩
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  decide +kernel
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 1070741557
noncomputable def c3139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1003403100c0cfcf3f3c31
noncomputable def c3139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230fbfcd0f373cd3f34c32
noncomputable def c3139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3139tl c3139tr
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3139t⟩
theorem c3139tl_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tl.values = true := by
  decide +kernel
theorem c3139tr_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139tr.values = true := by
  decide +kernel
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3139tl c3139tr (by decide +kernel) c3139tl_closed c3139tr_closed
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 1070901557
noncomputable def c3140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0cfcf3f00f1
noncomputable def c3140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230fbfcd0f373cd3f34c32
noncomputable def c3140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3140tl c3140tr
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3140t⟩
theorem c3140tl_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tl.values = true := by
  decide +kernel
theorem c3140tr_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140tr.values = true := by
  decide +kernel
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3140tl c3140tr (by decide +kernel) c3140tl_closed c3140tr_closed
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 1071061557
noncomputable def c3141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8c3e03c400d00c0cfc00c40cd
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3141t⟩
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  decide +kernel
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 1071541557
noncomputable def c3142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8c3e03c400d00c0cfc00c40cd
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  decide +kernel
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 16428837557
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ec0cfc3303c4c0d00c0cf033f03cd
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 17708837557
noncomputable def c3144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc3303c403033f03cd
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3144t⟩
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 1) c3144t.values = true := by
  decide +kernel
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 1068853557
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc0f10f34cfc00c03303ff0c3e
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 1069181557
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc73f313fcc40f313ccc7f3310fcc433313c0c7f031300c400300c3f330fcf00c73331
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033fcf08303e0cf08f0c2fc308f3c2cc008c3cdf0f37c0cdf0034c0cd00f37f002
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 2) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 1069821557
noncomputable def c3147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8fc230fbc330f3433103c4cfc00c033c3ff0cc2
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3147t⟩
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 1) c3147t.values = true := by
  decide +kernel
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 1069981557
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0c3403100c0cfc3ff0331
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3c08cc23f08f3e
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 1070621557
noncomputable def c3149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc40f1fff3cfc3ff0031fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c3149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccf3233c8fcd33343cd30c8ff2
noncomputable def c3149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3149tl c3149tr
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3149t⟩
theorem c3149tl_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tl.values = true := by
  decide +kernel
theorem c3149tr_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149tr.values = true := by
  decide +kernel
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 1) c3149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3149tl c3149tr (by decide +kernel) c3149tl_closed c3149tr_closed
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 1070781557
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x259471500014751c54000328e2810000ea38a0400026ee281994e0000a067198000281000000006000028009bac394e0000a040000003281
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e28ea4d2ce38a3a934002ba8ea4d2ce2ea3a936338ba8ea4d01660c51d1671983147459c660003094059d1d47459c674751d14002812ca4d
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1275669) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa7280003828cca0000e0a719e28e8d19c660062344059800965d0166ea3a346719ba8e8d12ce200629363388018a4d016604b2344059e28e8d1
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156000120e33883149ba000a04de6ea33880009e22ce347526ea338d1d49ba2ce200266c8002a5949ba000b47526e8b3883149ba
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420451633741) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc0137062947512ca628e751c04b00048000), (unpackWindows 10 3 5 0x271980b38ce259c66539ca78cca53940028000), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1275669) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420451633741) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 1071581557
noncomputable def c3151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333c8ff230f80f100c0cfc0cc43cd
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3151t⟩
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  decide +kernel
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 1069829557
noncomputable def c3152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc3cd0c08ffc00c0cfc03c4c3e
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3152t⟩
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  decide +kernel
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 1069989557
noncomputable def c3153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x800d0f3403100c0cfc3ff00f1
noncomputable def c3153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e0c08f0230fbc33
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3153t⟩
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tl.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153tr.values = true := by
  decide +kernel
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 1) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 1070149557
noncomputable def c3154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc3cd0008ffc00c0cfc03c4302
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3154t⟩
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  decide +kernel
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 1070629557
noncomputable def c3155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f3433230f8cfc00c0cf03fc00f1
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3155t⟩
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  decide +kernel
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 1071589557
noncomputable def c3156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc3cd0cc8ffc00c0cfc03c4c3e
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3156t⟩
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 1) c3156t.values = true := by
  decide +kernel
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 1071749557
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3303c83cd0cc8ffc00c0cfc03c43f2
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 11308877557
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83cd30f8f3e3ff00f100c00f033f03f1
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf3f0cc333fccfff3
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 24108877557
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83cd30f8f3e3ff00f100c00f033f03f1
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cc333fccfff3
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 1) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 1068893557
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303c403033f03fd
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 1069061557
noncomputable def c3161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf1f3c7cfc00c303033f3c31
noncomputable def c3161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0fbffdf3f43fd3ff7c02
noncomputable def c3161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3161tl c3161tr
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3161t⟩
theorem c3161tl_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tl.values = true := by
  decide +kernel
theorem c3161tr_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161tr.values = true := by
  decide +kernel
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3161tl c3161tr (by decide +kernel) c3161tl_closed c3161tr_closed
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 1069221557
noncomputable def c3162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cfcf3f3c31
noncomputable def c3162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230fbffd0ff73fd3ff4c02
noncomputable def c3162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3162tl c3162tr
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3162t⟩
theorem c3162tl_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tl.values = true := by
  decide +kernel
theorem c3162tr_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162tr.values = true := by
  decide +kernel
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3162tl c3162tr (by decide +kernel) c3162tl_closed c3162tr_closed
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 1069381557
noncomputable def c3163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc3c7c3d33f7c3100c0cfcf3f00f1
noncomputable def c3163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230f8002cff4ffdfff7002
noncomputable def c3163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3163tl c3163tr
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3163t⟩
theorem c3163tl_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tl.values = true := by
  decide +kernel
theorem c3163tr_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163tr.values = true := by
  decide +kernel
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3163tl c3163tr (by decide +kernel) c3163tl_closed c3163tr_closed
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 1069541557
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ec0cfffdf3f43fd3ff7c02
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 1069861557
noncomputable def c3165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4cfc00c0c3cf0f3cfc
noncomputable def c3165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230f8ffd33f7cfd0ff7ffd
noncomputable def c3165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3165tl c3165tr
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3165t⟩
theorem c3165tl_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tl.values = true := by
  decide +kernel
theorem c3165tr_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165tr.values = true := by
  decide +kernel
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3165tl c3165tr (by decide +kernel) c3165tl_closed c3165tr_closed
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 1070021557
noncomputable def c3166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f008c3e3ff7cfd0ff7ffdf0f40f130f7cfc00c0cfcf0c4cfd
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3166t⟩
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  decide +kernel
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 1070181557
noncomputable def c3167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3efff43fd3ff7c0233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3167t⟩
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  decide +kernel
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 1070661557
noncomputable def c3168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e3ff7cfd0ff7ffdf0f7c3103c4cfc00c3c30f3f0cfd
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3168t⟩
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  decide +kernel
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 1070821557
noncomputable def c3169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3169t⟩
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  decide +kernel
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 1070981557
noncomputable def c3170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3170t⟩
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  decide +kernel
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 1071141557
noncomputable def c3171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  decide +kernel
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 1071461557
noncomputable def c3172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3172t⟩
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  decide +kernel
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 1071621557
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 16428917557
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffff4c3ef0cfc3d0ff7cfc00c0cfc03c4ffd
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 17708917557
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc3fd3ff7cfc00c0cfc03c7ffd
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 3628933557
noncomputable def c3176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f40ffc003c40ff103fc0fff0000c0f0f03cfc030fc
noncomputable def c3176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c0ccf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c3176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3176tl c3176tr
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3176t⟩
theorem c3176tl_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tl.values = true := by
  decide +kernel
theorem c3176tr_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176tr.values = true := by
  decide +kernel
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 2) c3176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3176tl c3176tr (by decide +kernel) c3176tl_closed c3176tr_closed
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 16428933557
noncomputable def c3177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03dfc3f4fffc003c40ff13c3f0f3fc000c00ff00c3f00ffc
noncomputable def c3177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e0cff7f3fd0fff433fe
noncomputable def c3177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3177tl c3177tr
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3177t⟩
theorem c3177tl_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tl.values = true := by
  decide +kernel
theorem c3177tr_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177tr.values = true := by
  decide +kernel
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 2) c3177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3177tl c3177tr (by decide +kernel) c3177tl_closed c3177tr_closed
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 3628941557
noncomputable def c3178tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16200676a63b88019da92c54000327400055b7695000176dda577150000c9d0000dbb4a04000000328100007ab4a04b1d8007ac4000000006000028007aa4dc76001eb1000000f5695
noncomputable def c3178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x589eafdc98ee27abf724b1db6edbc5dc767ab6f14002b6edbc5dc76dbb6f177195db77b5000a7ab6f1771955b77b5dc6403d5ed4b1955b77b52c6576dded4b1d9eadbc5
noncomputable def c3178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762626135989) c3178tll c3178tlr
noncomputable def c3178trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1d80f58bedc7603d62f8002d5b78b6000a000123800280f58b6000b76de2da3b8d5b76ed016376ddbb63b880f56ed8ee2dbbf72405880f56ed016356ddbb63b8ddb76ed
noncomputable def c3178trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58b6ed95f8ee2dbb657c0589ead95f0162001d55e3b880075578ee27ab657f71d80008e601520000e0f71dddb78bedc7756de2f8b1dddb78be2c76000239a3b88000383
noncomputable def c3178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763922970814) c3178trl c3178trr
noncomputable def c3178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23814143433) c3178tl c3178tr
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176deadb80f56dda7ab40038000), (unpackWindows 6 3 5 0x371d963b8ee202c40028000), c3178t⟩
theorem c3178tll_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tll.values = true := by
  decide +kernel
theorem c3178tlr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tlr.values = true := by
  decide +kernel
theorem c3178tl_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762626135989) c3178tll c3178tlr (by decide +kernel) c3178tll_closed c3178tlr_closed
theorem c3178trl_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178trl.values = true := by
  decide +kernel
theorem c3178trr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178trr.values = true := by
  decide +kernel
theorem c3178tr_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763922970814) c3178trl c3178trr (by decide +kernel) c3178trl_closed c3178trr_closed
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 2) c3178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23814143433) c3178tl c3178tr (by decide +kernel) c3178tl_closed c3178tr_closed
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 16428941557
noncomputable def c3179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fd03fc7f03d000c030fc003c4f0fd
noncomputable def c3179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c3179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3179tl c3179tr
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3179t⟩
theorem c3179tl_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tl.values = true := by
  decide +kernel
theorem c3179tr_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179tr.values = true := by
  decide +kernel
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 2) c3179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3179tl c3179tr (by decide +kernel) c3179tl_closed c3179tr_closed
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 17708941557
noncomputable def c3180tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15cd5a5400066ad281000003cda540004f356958bd6001e77000000032810000000060000280079a42bd6001e7700001e6d281
noncomputable def c3180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15f5cd73162f8e6b9abd015f3cd7315f17cf35cc58be279e6af4002e6b9abd7c5e03cf2b40029e79abd2be279e6af4af8e6b9abd
noncomputable def c3180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23489100973) c3180tll c3180tlr
noncomputable def c3180trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8be33cd5f98af880f37e68be203cdf98af8cf357e6000a03cded8002cf357b6000a0001238af58000b9e8bd60002e78002d7357b6
noncomputable def c3180trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17e6b98d7015e79e635df179e798d7015f9ae635c05780075cf8be35cd5f9805480003837aee0000e0df1780075cf
noncomputable def c3180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753992423398) c3180trl c3180trr
noncomputable def c3180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136703458501) c3180tl c3180tr
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae4f3cd7359e6a03cc0038000), (unpackWindows 8 3 5 0x8be257c5f1780af8bd657ac0028000), c3180t⟩
theorem c3180tll_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tll.values = true := by
  decide +kernel
theorem c3180tlr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tlr.values = true := by
  decide +kernel
theorem c3180tl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23489100973) c3180tll c3180tlr (by decide +kernel) c3180tll_closed c3180tlr_closed
theorem c3180trl_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trl.values = true := by
  decide +kernel
theorem c3180trr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180trr.values = true := by
  decide +kernel
theorem c3180tr_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753992423398) c3180trl c3180trr (by decide +kernel) c3180trl_closed c3180trr_closed
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 2) c3180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136703458501) c3180tl c3180tr (by decide +kernel) c3180tl_closed c3180tr_closed
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 1069269557
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230f80fd00c0cfc03c43fd
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 1069909557
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc0f10ff4cfc00c03303ff03c2
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 1070069557
noncomputable def c3183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30833d0ff433100c0cfc3ff00f1
noncomputable def c3183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e0f08fc230fbc33
noncomputable def c3183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3183tl c3183tr
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3183t⟩
theorem c3183tl_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tl.values = true := by
  decide +kernel
theorem c3183tr_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183tr.values = true := by
  decide +kernel
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3183tl c3183tr (by decide +kernel) c3183tl_closed c3183tr_closed
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 1070229557
noncomputable def c3184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330c083fd0008ffc00c0cfc03c43c2
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3184t⟩
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  decide +kernel
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 1070709557
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f230f80f100c0cfc3ff03fd
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 1071829557
noncomputable def c3186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8c3e03c403033f03fd
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3186t⟩
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  decide +kernel
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 3628957557
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff40ffdf00f7c0fd00ff43ffc003c430fc000c00ff00cff00ff1
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c0ff33ffccf0cf3c0ccf0f30c0f833fe0fff8f3f3
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 2) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 11308957557
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc43fd30f8ffc00c03f033f00f1
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f33ffbc33f3cfff3
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 16428957557
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fdfc0f7f0fd00ff400f1000c00ff00c3f00ff1
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf0330c0f833fe0fff80ff3
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 2) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 17708957557
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ef58000a9e000b169d23a6f58000a9e4dde03c72b673780f1cadbcde03c72b4002800048e0000d38ca06ef580078d40000000ca0400280078a40000000060000045a71809bd6001e35000000f1695
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbcde001d71d37780075c72a6e78e66fef399e399bf4de678e66fe73780075c7015278b6e7deba8000383000078b4e0d37980f17e69ce603c5f9af3980f17e601520000e0e7399e399bf
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728937469878) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf13c5b169c0038000), (unpackWindows 12 3 5 0x2a6e9bcef39ce734ddf79be737ddeb9bd602a40028000), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728937469878) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 24108957557
noncomputable def c3191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fccffef0cfc3f30f83f10ff4cfc00c03f003c4cfe
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3191t⟩
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  decide +kernel
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 2349765577
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10308cfccff0ffc0cf333c00c0330c0f30fc
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccf0ffbc333f08c3e3cfbf33
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 2350245577
noncomputable def c3193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cc20fc4cf1f3c4ff1f3f303c33f00f000c3030c3c00f1
noncomputable def c3193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3fc0f0c3ff0ffff83fe3ff8cfe30fbc3ef3fbc33
noncomputable def c3193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c3193tl c3193tr
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3193t⟩
theorem c3193tl_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tl.values = true := by
  decide +kernel
theorem c3193tr_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193tr.values = true := by
  decide +kernel
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c3193tl c3193tr (by decide +kernel) c3193tl_closed c3193tr_closed
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 2351365577
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbcf10fc40f13ff3ffc33c43fc33f3cfcc0f0030c0c03f0c3f33fc
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef0ccccf0ffbc3e33fbff20fc8ff230f8ffe
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 1) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 2351845577
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c83f133c8cf1cff00f1f3c7cfcc3f0cfcc0f0030c0c03f003f03fc
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0fcfc0ff33fffe0ff8ffef0f8ff2ffc8c3e33fbc33
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 3628813577
noncomputable def c3196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3fecffbc33c3c700d00c0cfc03c4c3e
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3196t⟩
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 1) c3196t.values = true := by
  decide +kernel
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 3628853577
noncomputable def c3197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c03730d3cc0cfc00c0c300cc0ffc
noncomputable def c3197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcf3ffccccf0ffbc33cf34c3e3cfbf33
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3197t⟩
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tl.values = true := by
  decide +kernel
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197tr.values = true := by
  decide +kernel
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 1) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 3628941577
noncomputable def c3198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3ffbc3e0ffbffec0f4cf1f3c7cfc00c0cfc03c4c3e
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3198t⟩
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 1) c3198t.values = true := by
  decide +kernel
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 4909445577
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3c43c2cf08cfc00c00fcc3f00f1
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0cfc33f3fec0f8c3e0ff8c33
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 4910245577
noncomputable def c3200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fbcfc20ff0833c200f0bc3c203f0803f133ff000f10c3f00030033c0c0fc0f3f3c002
noncomputable def c3200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3fc3c30cf3c03f33f3cffcc0f0f03ccf30333c0cc3cfe33cf830fe00ff8ff33
noncomputable def c3200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3200tl c3200tr
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c3200t⟩
theorem c3200tl_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tl.values = true := by
  decide +kernel
theorem c3200tr_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200tr.values = true := by
  decide +kernel
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 2) c3200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3200tl c3200tr (by decide +kernel) c3200tl_closed c3200tr_closed
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 4910565577
noncomputable def c3201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f10fcb3f233f3cfc00c00fcc3f00f1
noncomputable def c3201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccfcff8ffec0f8c3e0ffbffe
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3201t⟩
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201tl.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201tr.values = true := by
  decide +kernel
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 4911845577
noncomputable def c3202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c0fcf00ffb30333c0cc33f2300f830fc000c0c0fc003c4303e
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3202t⟩
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 2) c3202t.values = true := by
  decide +kernel
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 6188829577
noncomputable def c3203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c3203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ff10fc73f13fc43cd
noncomputable def c3203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3203tll c3203tlr
noncomputable def c3203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f00fc0cfc33303fffecff8ffef3f80fec3f8cfe0ff8033
noncomputable def c3203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3203tl c3203tr
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3203t⟩
theorem c3203tll_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tll.values = true := by
  decide +kernel
theorem c3203tlr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tlr.values = true := by
  decide +kernel
theorem c3203tl_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3203tll c3203tlr (by decide +kernel) c3203tll_closed c3203tlr_closed
theorem c3203tr_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203tr.values = true := by
  decide +kernel
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3203tl c3203tr (by decide +kernel) c3203tl_closed c3203tr_closed
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 6188837577
noncomputable def c3204tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0cf000c00f0c3c3cf0
noncomputable def c3204tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ff10fc73f13fc43cd
noncomputable def c3204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c3204tll c3204tlr
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f0cf333fc0f003f00f033f033fff8033cff8cfef3f83fe3ffbc33
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3204t⟩
theorem c3204tll_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tll.values = true := by
  decide +kernel
theorem c3204tlr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tlr.values = true := by
  decide +kernel
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c3204tll c3204tlr (by decide +kernel) c3204tll_closed c3204tlr_closed
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 6188877577
noncomputable def c3205tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13851f73dc057527dcf701fd49f73dc0c7527dcf7000549f73dc0000000006000006ec7180000a001ea913d49f73dc0
noncomputable def c3205tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fd4cf73dc001533dcf7013d4cf73dc057533dcf7030ac1f73dc0001e7dcf700a9c1f73dc0ea707dcf7000004f73dc0
noncomputable def c3205tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478843907520) c3205tllll c3205tlllr
noncomputable def c3205tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fd48007de0c2b13dcf7013d48007de05752001f780a9c4f73dc04e153dcf7015854f73dc0001f3dcf703a9c4f73dc0
noncomputable def c3205tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a7a03eec9400058e32810001b9eca04054cf73de04e14001f7815850007de003d8001f7800000003281
noncomputable def c3205tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3424296926688) c3205tllrl c3205tllrr
noncomputable def c3205tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3424380206528) c3205tlll c3205tllr
noncomputable def c3205tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfeee7bb252a7bb9eec97a9eee7bb25c2bbb9eec9558e80fbb25c2ba03eec940fe80fbb254e3a03eec94002ee7bb25
noncomputable def c3205tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e03efac7a9c6e7bea9c2b1b9efaa70ac00fbea9563bb9eec94a9c00fbea9ea7003efaa4a9c6e7bea9
noncomputable def c3205tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1344037960485) c3205tlrll c3205tlrlr
noncomputable def c3205tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eec748e4e15b9efb855856e7bee1000a0001239fd4ee7bee10153b9efb853d4ee7bee15753b9efb871d4ee7bee1
noncomputable def c3205tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e3a7dcd3bba9e9f734eec2ba7dcd3b80029f734ee03fa001d3b938e80074ee563a001d3b8a9e9f734ee
noncomputable def c3205tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005462) c3205tlrrl c3205tlrrr
noncomputable def c3205tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115850045) c3205tlrl c3205tlrr
noncomputable def c3205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4028277701413) c3205tll c3205tlr
noncomputable def c3205trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ac0000383563b3dcd3b80548000383ea700000e0f0aecf734ee000b3dcd3b8a9ecf734eeea7b3dcd3b938ecf734ee
noncomputable def c3205trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5480fbc4f5614000307c0f60000c1f01533ddb07f1d48000c1f00013dd8e0c0004f768177f52000307d3850000c1f
noncomputable def c3205trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116345136003) c3205trlll c3205trllr
noncomputable def c3205trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13856e7bc4f4f53b9ef13d5d4ee7bc4fc753b9ef13d58500fbc4f575203ef13f1d480fbc4f4e1403ef13c054ee7bc4f
noncomputable def c3205trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x21b9ee76d38800fb9db562003ee76f0a800fb9db001e001d95ca9800fb9dbea6003ee76c0f800fb9db
noncomputable def c3205trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478926777423) c3205trlrl c3205trlrr
noncomputable def c3205trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1362713623631) c3205trll c3205trlr
noncomputable def c3205trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ac000756f2a71b9ee76ca9c000756fea70001d5bd3886e7b9dbea61b9ee76f0a86e7b9db03e1b9ee76d5886e7b9db
noncomputable def c3205trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57527dda1dc0549f768774f527dda1dfa9c4f7356fea707dcd5bf0ac1f7356f2a713dcd5bf0ac4f7356f
noncomputable def c3205trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729103676783) c3205trrll c3205trrlr
noncomputable def c3205trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13d4cf76877ea707dda1df0ac1f7687701533dda1dc0079f76877c7527dda1dd3851f7687756147dda1dca9c1f76877
noncomputable def c3205trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc2b13dda1dca9c4f76877ea713dda1dd5854f768777f533dda1df1d4cf768774e153dda1dc007cf76877
noncomputable def c3205trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500234868855) c3205trrrl c3205trrrr
noncomputable def c3205trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2187379304567) c3205trrl c3205trrr
noncomputable def c3205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728112806363) c3205trl c3205trr
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1481394042094) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdcf603ee7bb4f733ee7bb1c0038000), (unpackWindows 20 3 5 0x563a9c740fee15dea7a54f70ac75382a70003c0f62b0a4e158ea5fd4aba94f5202a40028000), c3205t⟩
theorem c3205tllll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tllll.values = true := by
  decide +kernel
theorem c3205tlllr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlllr.values = true := by
  decide +kernel
theorem c3205tlll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478843907520) c3205tllll c3205tlllr (by decide +kernel) c3205tllll_closed c3205tlllr_closed
theorem c3205tllrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tllrl.values = true := by
  decide +kernel
theorem c3205tllrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tllrr.values = true := by
  decide +kernel
theorem c3205tllr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3424296926688) c3205tllrl c3205tllrr (by decide +kernel) c3205tllrl_closed c3205tllrr_closed
theorem c3205tll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3424380206528) c3205tlll c3205tllr (by decide +kernel) c3205tlll_closed c3205tllr_closed
theorem c3205tlrll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrll.values = true := by
  decide +kernel
theorem c3205tlrlr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrlr.values = true := by
  decide +kernel
theorem c3205tlrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1344037960485) c3205tlrll c3205tlrlr (by decide +kernel) c3205tlrll_closed c3205tlrlr_closed
theorem c3205tlrrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrrl.values = true := by
  decide +kernel
theorem c3205tlrrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrrr.values = true := by
  decide +kernel
theorem c3205tlrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005462) c3205tlrrl c3205tlrrr (by decide +kernel) c3205tlrrl_closed c3205tlrrr_closed
theorem c3205tlr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115850045) c3205tlrl c3205tlrr (by decide +kernel) c3205tlrl_closed c3205tlrr_closed
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4028277701413) c3205tll c3205tlr (by decide +kernel) c3205tll_closed c3205tlr_closed
theorem c3205trlll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trlll.values = true := by
  decide +kernel
theorem c3205trllr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trllr.values = true := by
  decide +kernel
theorem c3205trll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116345136003) c3205trlll c3205trllr (by decide +kernel) c3205trlll_closed c3205trllr_closed
theorem c3205trlrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trlrl.values = true := by
  decide +kernel
theorem c3205trlrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trlrr.values = true := by
  decide +kernel
theorem c3205trlr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478926777423) c3205trlrl c3205trlrr (by decide +kernel) c3205trlrl_closed c3205trlrr_closed
theorem c3205trl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1362713623631) c3205trll c3205trlr (by decide +kernel) c3205trll_closed c3205trlr_closed
theorem c3205trrll_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrll.values = true := by
  decide +kernel
theorem c3205trrlr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrlr.values = true := by
  decide +kernel
theorem c3205trrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729103676783) c3205trrll c3205trrlr (by decide +kernel) c3205trrll_closed c3205trrlr_closed
theorem c3205trrrl_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrrl.values = true := by
  decide +kernel
theorem c3205trrrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrrr.values = true := by
  decide +kernel
theorem c3205trrr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500234868855) c3205trrrl c3205trrrr (by decide +kernel) c3205trrrl_closed c3205trrrr_closed
theorem c3205trr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2187379304567) c3205trrl c3205trrr (by decide +kernel) c3205trrl_closed c3205trrr_closed
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728112806363) c3205trl c3205trr (by decide +kernel) c3205trl_closed c3205trr_closed
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 2) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1481394042094) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
noncomputable def c3206M : Machine 4 := unpackMachine4 6188893577
noncomputable def c3206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1f3f3cf033f30f000c00f033c00f1
noncomputable def c3206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff0cc033c0cf00f3ff83fecff8cfefff4c3ef3fbffe
noncomputable def c3206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3206tl c3206tr
noncomputable def c3206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3206t⟩
theorem c3206tl_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tl.values = true := by
  decide +kernel
theorem c3206tr_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206tr.values = true := by
  decide +kernel
theorem c3206t_closed : every (GhostNGram.checkLocal c3206M c3206S 1) c3206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3206tl c3206tr (by decide +kernel) c3206tl_closed c3206tr_closed
noncomputable def c3206 : VerifiedNonhalting4 := ⟨c3206M,
  GhostNGram.check_neverHalts c3206M c3206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3206t_closed)⟩
noncomputable def c3207M : Machine 4 := unpackMachine4 6188909577
noncomputable def c3207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1f3f3cf033f30f000c00f033c00f1
noncomputable def c3207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff0cc033c0cf00f3ff83fecff8cfefff4c3ef3fbffe
noncomputable def c3207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3207tl c3207tr
noncomputable def c3207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3207t⟩
theorem c3207tl_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tl.values = true := by
  decide +kernel
theorem c3207tr_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207tr.values = true := by
  decide +kernel
theorem c3207t_closed : every (GhostNGram.checkLocal c3207M c3207S 1) c3207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3207tl c3207tr (by decide +kernel) c3207tl_closed c3207tr_closed
noncomputable def c3207 : VerifiedNonhalting4 := ⟨c3207M,
  GhostNGram.check_neverHalts c3207M c3207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3207t_closed)⟩
noncomputable def c3208M : Machine 4 := unpackMachine4 6188917577
noncomputable def c3208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1f3f3cf033f30f000c00f033c00f1
noncomputable def c3208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff0cc033c0cf00f3ff83fecff8cfefff4c3ef3fbffe
noncomputable def c3208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3208tl c3208tr
noncomputable def c3208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3208t⟩
theorem c3208tl_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tl.values = true := by
  decide +kernel
theorem c3208tr_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208tr.values = true := by
  decide +kernel
theorem c3208t_closed : every (GhostNGram.checkLocal c3208M c3208S 1) c3208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3208tl c3208tr (by decide +kernel) c3208tl_closed c3208tr_closed
noncomputable def c3208 : VerifiedNonhalting4 := ⟨c3208M,
  GhostNGram.check_neverHalts c3208M c3208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3208t_closed)⟩
noncomputable def c3209M : Machine 4 := unpackMachine4 6188941577
noncomputable def c3209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4cf000c00f0c3c3cf0
noncomputable def c3209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3ff7ffd30f83fdcfc4ff1ffc73fd
noncomputable def c3209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3209tll c3209tlr
noncomputable def c3209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cfc33003fffe0ffb3fe3ff8033
noncomputable def c3209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c3209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c3209trl c3209trr
noncomputable def c3209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3209tl c3209tr
noncomputable def c3209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3209t⟩
theorem c3209tll_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tll.values = true := by
  decide +kernel
theorem c3209tlr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tlr.values = true := by
  decide +kernel
theorem c3209tl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3209tll c3209tlr (by decide +kernel) c3209tll_closed c3209tlr_closed
theorem c3209trl_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209trl.values = true := by
  decide +kernel
theorem c3209trr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209trr.values = true := by
  decide +kernel
theorem c3209tr_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c3209trl c3209trr (by decide +kernel) c3209trl_closed c3209trr_closed
theorem c3209t_closed : every (GhostNGram.checkLocal c3209M c3209S 1) c3209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3209tl c3209tr (by decide +kernel) c3209tl_closed c3209tr_closed
noncomputable def c3209 : VerifiedNonhalting4 := ⟨c3209M,
  GhostNGram.check_neverHalts c3209M c3209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3209t_closed)⟩
noncomputable def c3210M : Machine 4 := unpackMachine4 6188949577
noncomputable def c3210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc4c3f1c03c730fc003c403f1fc3c3c0f03c3c300f0000c000f0303c030fc
noncomputable def c3210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f830fefcff4303ecc3f833fdccff4f3f10cfc733f1fcfc4f3fd
noncomputable def c3210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3210tll c3210tlr
noncomputable def c3210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c00ccfffe0fffb3ffeffffb0ffe33ffbc3fec0ff8c3fe03ffbcffe
noncomputable def c3210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3c33cf0c33f30cfccf3ff00f3033cc00f3c0cf000f3c03fc0cf
noncomputable def c3210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c3210trl c3210trr
noncomputable def c3210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3210tl c3210tr
noncomputable def c3210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3210t⟩
theorem c3210tll_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tll.values = true := by
  decide +kernel
theorem c3210tlr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tlr.values = true := by
  decide +kernel
theorem c3210tl_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3210tll c3210tlr (by decide +kernel) c3210tll_closed c3210tlr_closed
theorem c3210trl_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210trl.values = true := by
  decide +kernel
theorem c3210trr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210trr.values = true := by
  decide +kernel
theorem c3210tr_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c3210trl c3210trr (by decide +kernel) c3210trl_closed c3210trr_closed
theorem c3210t_closed : every (GhostNGram.checkLocal c3210M c3210S 2) c3210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3210tl c3210tr (by decide +kernel) c3210tl_closed c3210tr_closed
noncomputable def c3210 : VerifiedNonhalting4 := ⟨c3210M,
  GhostNGram.check_neverHalts c3210M c3210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3210t_closed)⟩
noncomputable def c3211M : Machine 4 := unpackMachine4 6188957577
noncomputable def c3211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc4c3f1c03c730fc003c403f1fc3c3c0f03c3c300f0000c000f0303c030fc
noncomputable def c3211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f830fefcff4303ecc3f833fdccff4f3f10cfc733f1fcfc4f3fd
noncomputable def c3211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c3211tll c3211tlr
noncomputable def c3211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cf00f0003cc00ffc03f0033f00cfc3fec0ff8c3fe000ccf033
noncomputable def c3211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3fc3cf03f3f03cfcc33c03cf30f3f0fcf
noncomputable def c3211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c3211trl c3211trr
noncomputable def c3211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3211tl c3211tr
noncomputable def c3211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3211t⟩
theorem c3211tll_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tll.values = true := by
  decide +kernel
theorem c3211tlr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tlr.values = true := by
  decide +kernel
theorem c3211tl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c3211tll c3211tlr (by decide +kernel) c3211tll_closed c3211tlr_closed
theorem c3211trl_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trl.values = true := by
  decide +kernel
theorem c3211trr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211trr.values = true := by
  decide +kernel
theorem c3211tr_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c3211trl c3211trr (by decide +kernel) c3211trl_closed c3211trr_closed
theorem c3211t_closed : every (GhostNGram.checkLocal c3211M c3211S 2) c3211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3211tl c3211tr (by decide +kernel) c3211tl_closed c3211tr_closed
noncomputable def c3211 : VerifiedNonhalting4 := ⟨c3211M,
  GhostNGram.check_neverHalts c3211M c3211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3211t_closed)⟩
noncomputable def c3212M : Machine 4 := unpackMachine4 8749445577
noncomputable def c3212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf80c230f8ffc00c033c33f00f1
noncomputable def c3212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fff3f0cff33f3cc00f
noncomputable def c3212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3212tl c3212tr
noncomputable def c3212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3212t⟩
theorem c3212tl_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tl.values = true := by
  decide +kernel
theorem c3212tr_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212tr.values = true := by
  decide +kernel
theorem c3212t_closed : every (GhostNGram.checkLocal c3212M c3212S 1) c3212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3212tl c3212tr (by decide +kernel) c3212tl_closed c3212tr_closed
noncomputable def c3212 : VerifiedNonhalting4 := ⟨c3212M,
  GhostNGram.check_neverHalts c3212M c3212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3212t_closed)⟩
noncomputable def c3213M : Machine 4 := unpackMachine4 8749765577
noncomputable def c3213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff330ffbc33f3ccc3e03c40c233f00300cc033c3ff0f3e
noncomputable def c3213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3213t⟩
theorem c3213t_closed : every (GhostNGram.checkLocal c3213M c3213S 1) c3213t.values = true := by
  decide +kernel
noncomputable def c3213 : VerifiedNonhalting4 := ⟨c3213M,
  GhostNGram.check_neverHalts c3213M c3213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3213t_closed)⟩
noncomputable def c3214M : Machine 4 := unpackMachine4 8750245577
noncomputable def c3214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe3cf80fe03080f10fc4c3e33f033c3cf003c00c00f030f0ffc
noncomputable def c3214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcf3ffcc3333ffbc33fccfc0f
noncomputable def c3214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3214tl c3214tr
noncomputable def c3214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3214t⟩
theorem c3214tl_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tl.values = true := by
  decide +kernel
theorem c3214tr_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214tr.values = true := by
  decide +kernel
theorem c3214t_closed : every (GhostNGram.checkLocal c3214M c3214S 1) c3214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3214tl c3214tr (by decide +kernel) c3214tl_closed c3214tr_closed
noncomputable def c3214 : VerifiedNonhalting4 := ⟨c3214M,
  GhostNGram.check_neverHalts c3214M c3214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3214t_closed)⟩
noncomputable def c3215M : Machine 4 := unpackMachine4 8751365577
noncomputable def c3215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe03c80f10fc4c3e33f033c3cf003c00c03f030f0ffc
noncomputable def c3215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcf3ffcfc330ff8ffefccfc0f
noncomputable def c3215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3215tl c3215tr
noncomputable def c3215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3215t⟩
theorem c3215tl_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tl.values = true := by
  decide +kernel
theorem c3215tr_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215tr.values = true := by
  decide +kernel
theorem c3215t_closed : every (GhostNGram.checkLocal c3215M c3215S 1) c3215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3215tl c3215tr (by decide +kernel) c3215tl_closed c3215tr_closed
noncomputable def c3215 : VerifiedNonhalting4 := ⟨c3215M,
  GhostNGram.check_neverHalts c3215M c3215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3215t_closed)⟩
noncomputable def c3216M : Machine 4 := unpackMachine4 8751525577
noncomputable def c3216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f8cfe30f83f103c8f3e3ff0f3c33f0c3c00c003c0cf00f1
noncomputable def c3216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33fff3303ff333ffbc33f3cfc0f
noncomputable def c3216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3216tl c3216tr
noncomputable def c3216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3216t⟩
theorem c3216tl_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tl.values = true := by
  decide +kernel
theorem c3216tr_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216tr.values = true := by
  decide +kernel
theorem c3216t_closed : every (GhostNGram.checkLocal c3216M c3216S 1) c3216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3216tl c3216tr (by decide +kernel) c3216tl_closed c3216tr_closed
noncomputable def c3216 : VerifiedNonhalting4 := ⟨c3216M,
  GhostNGram.check_neverHalts c3216M c3216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3216t_closed)⟩
noncomputable def c3217M : Machine 4 := unpackMachine4 8751845577
noncomputable def c3217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe3cf80fe03c80f10fc4c3e33f033c3cf003c00c03f030f0ffc
noncomputable def c3217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303c3f3ffcff333ffbc33f3cfc0f
noncomputable def c3217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3217tl c3217tr
noncomputable def c3217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3217t⟩
theorem c3217tl_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tl.values = true := by
  decide +kernel
theorem c3217tr_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217tr.values = true := by
  decide +kernel
theorem c3217t_closed : every (GhostNGram.checkLocal c3217M c3217S 1) c3217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3217tl c3217tr (by decide +kernel) c3217tl_closed c3217tr_closed
noncomputable def c3217 : VerifiedNonhalting4 := ⟨c3217M,
  GhostNGram.check_neverHalts c3217M c3217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3217t_closed)⟩
noncomputable def c3218M : Machine 4 := unpackMachine4 10028813577
noncomputable def c3218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d3fc7cf10fc7ff103c4cfcf3f00f000c3030c3c0cf1
noncomputable def c3218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc333ffbffef03ccfef3f8c3e3c37f0df0f83fe
noncomputable def c3218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c3218tl c3218tr
noncomputable def c3218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3218t⟩
theorem c3218tl_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tl.values = true := by
  decide +kernel
theorem c3218tr_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218tr.values = true := by
  decide +kernel
theorem c3218t_closed : every (GhostNGram.checkLocal c3218M c3218S 1) c3218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c3218tl c3218tr (by decide +kernel) c3218tl_closed c3218tr_closed
noncomputable def c3218 : VerifiedNonhalting4 := ⟨c3218M,
  GhostNGram.check_neverHalts c3218M c3218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3218t_closed)⟩
noncomputable def c3219M : Machine 4 := unpackMachine4 10028821577
noncomputable def c3219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cc30d00c0cfc03c4c3e
noncomputable def c3219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3219t⟩
theorem c3219t_closed : every (GhostNGram.checkLocal c3219M c3219S 1) c3219t.values = true := by
  decide +kernel
noncomputable def c3219 : VerifiedNonhalting4 := ⟨c3219M,
  GhostNGram.check_neverHalts c3219M c3219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3219t_closed)⟩
noncomputable def c3220M : Machine 4 := unpackMachine4 10028853577
noncomputable def c3220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cf830d30f8ffc00c0cfc03c43fe
noncomputable def c3220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3220t⟩
theorem c3220t_closed : every (GhostNGram.checkLocal c3220M c3220S 1) c3220t.values = true := by
  decide +kernel
noncomputable def c3220 : VerifiedNonhalting4 := ⟨c3220M,
  GhostNGram.check_neverHalts c3220M c3220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3220t_closed)⟩
noncomputable def c3221M : Machine 4 := unpackMachine4 10028893577
noncomputable def c3221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e0ffbc3303c433d00c0cf033f03fd
noncomputable def c3221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3221t⟩
theorem c3221t_closed : every (GhostNGram.checkLocal c3221M c3221S 1) c3221t.values = true := by
  decide +kernel
noncomputable def c3221 : VerifiedNonhalting4 := ⟨c3221M,
  GhostNGram.check_neverHalts c3221M c3221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3221t_closed)⟩
noncomputable def c3222M : Machine 4 := unpackMachine4 10028901577
noncomputable def c3222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7cf10cf40f100c0cfcf3f0cf1
noncomputable def c3222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c3222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3222tl c3222tr
noncomputable def c3222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3222t⟩
theorem c3222tl_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tl.values = true := by
  decide +kernel
theorem c3222tr_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222tr.values = true := by
  decide +kernel
theorem c3222t_closed : every (GhostNGram.checkLocal c3222M c3222S 1) c3222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3222tl c3222tr (by decide +kernel) c3222tl_closed c3222tr_closed
noncomputable def c3222 : VerifiedNonhalting4 := ⟨c3222M,
  GhostNGram.check_neverHalts c3222M c3222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3222t_closed)⟩
noncomputable def c3223M : Machine 4 := unpackMachine4 10028941577
noncomputable def c3223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cf833d30f8ffc00c0cfc03c43fe
noncomputable def c3223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3223t⟩
theorem c3223t_closed : every (GhostNGram.checkLocal c3223M c3223S 1) c3223t.values = true := by
  decide +kernel
noncomputable def c3223 : VerifiedNonhalting4 := ⟨c3223M,
  GhostNGram.check_neverHalts c3223M c3223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3223t_closed)⟩
noncomputable def c3224M : Machine 4 := unpackMachine4 11309445577
noncomputable def c3224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83fe0cf83c230f8f3e0fc4ffc03c4cfc00c03f00ff0302
noncomputable def c3224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cfffcc3f33fcccf3f0cc0f3f3cfc0f
noncomputable def c3224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3224tl c3224tr
noncomputable def c3224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3224t⟩
theorem c3224tl_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tl.values = true := by
  decide +kernel
theorem c3224tr_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224tr.values = true := by
  decide +kernel
theorem c3224t_closed : every (GhostNGram.checkLocal c3224M c3224S 1) c3224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3224tl c3224tr (by decide +kernel) c3224tl_closed c3224tr_closed
noncomputable def c3224 : VerifiedNonhalting4 := ⟨c3224M,
  GhostNGram.check_neverHalts c3224M c3224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3224t_closed)⟩
noncomputable def c3225M : Machine 4 := unpackMachine4 11309765577
noncomputable def c3225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e03c43c230f83fc00c033033f0ffc
noncomputable def c3225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcfff3333ccf30ffbc33fccfcf3
noncomputable def c3225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3225tl c3225tr
noncomputable def c3225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3225t⟩
theorem c3225tl_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tl.values = true := by
  decide +kernel
theorem c3225tr_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225tr.values = true := by
  decide +kernel
theorem c3225t_closed : every (GhostNGram.checkLocal c3225M c3225S 1) c3225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3225tl c3225tr (by decide +kernel) c3225tl_closed c3225tr_closed
noncomputable def c3225 : VerifiedNonhalting4 := ⟨c3225M,
  GhostNGram.check_neverHalts c3225M c3225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3225t_closed)⟩
noncomputable def c3226M : Machine 4 := unpackMachine4 11310245577
noncomputable def c3226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff833e0f08c3e3cf8ffc03c4cfc00c00f00ff03f1
noncomputable def c3226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fcf33fcff33f0cc33333cfff3
noncomputable def c3226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3226tl c3226tr
noncomputable def c3226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3226t⟩
theorem c3226tl_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tl.values = true := by
  decide +kernel
theorem c3226tr_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226tr.values = true := by
  decide +kernel
theorem c3226t_closed : every (GhostNGram.checkLocal c3226M c3226S 1) c3226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3226tl c3226tr (by decide +kernel) c3226tl_closed c3226tr_closed
noncomputable def c3226 : VerifiedNonhalting4 := ⟨c3226M,
  GhostNGram.check_neverHalts c3226M c3226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3226t_closed)⟩
noncomputable def c3227M : Machine 4 := unpackMachine4 11311365577
noncomputable def c3227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0fc8c3e0cf8ffc03c4cfc00c03f00ff03f1
noncomputable def c3227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c3227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3227tl c3227tr
noncomputable def c3227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3227t⟩
theorem c3227tl_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tl.values = true := by
  decide +kernel
theorem c3227tr_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227tr.values = true := by
  decide +kernel
theorem c3227t_closed : every (GhostNGram.checkLocal c3227M c3227S 1) c3227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3227tl c3227tr (by decide +kernel) c3227tl_closed c3227tr_closed
noncomputable def c3227 : VerifiedNonhalting4 := ⟨c3227M,
  GhostNGram.check_neverHalts c3227M c3227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3227t_closed)⟩
noncomputable def c3228M : Machine 4 := unpackMachine4 11311525577
noncomputable def c3228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f83f230f833e3ff00f100c0cfc0ff03f1
noncomputable def c3228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c3228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3228tl c3228tr
noncomputable def c3228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3228t⟩
theorem c3228tl_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tl.values = true := by
  decide +kernel
theorem c3228tr_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228tr.values = true := by
  decide +kernel
theorem c3228t_closed : every (GhostNGram.checkLocal c3228M c3228S 1) c3228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3228tl c3228tr (by decide +kernel) c3228tl_closed c3228tr_closed
noncomputable def c3228 : VerifiedNonhalting4 := ⟨c3228M,
  GhostNGram.check_neverHalts c3228M c3228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3228t_closed)⟩
noncomputable def c3229M : Machine 4 := unpackMachine4 11311845577
noncomputable def c3229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0fc8c3e0cf8ffc03c4cfc00c03f00ff03f1
noncomputable def c3229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33c3f33fcccf33ffbc33f3cfff3
noncomputable def c3229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3229tl c3229tr
noncomputable def c3229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3229t⟩
theorem c3229tl_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tl.values = true := by
  decide +kernel
theorem c3229tr_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229tr.values = true := by
  decide +kernel
theorem c3229t_closed : every (GhostNGram.checkLocal c3229M c3229S 1) c3229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3229tl c3229tr (by decide +kernel) c3229tl_closed c3229tr_closed
noncomputable def c3229 : VerifiedNonhalting4 := ⟨c3229M,
  GhostNGram.check_neverHalts c3229M c3229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3229t_closed)⟩
noncomputable def c3230M : Machine 4 := unpackMachine4 12588805577
noncomputable def c3230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0cc3fe3cf8cfe3ff80f10fc4cfc00c00f03ff0c3e
noncomputable def c3230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fc0f0c3c00ff3cfff3303cf0f
noncomputable def c3230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3230tl c3230tr
noncomputable def c3230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3230t⟩
theorem c3230tl_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tl.values = true := by
  decide +kernel
theorem c3230tr_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230tr.values = true := by
  decide +kernel
theorem c3230t_closed : every (GhostNGram.checkLocal c3230M c3230S 1) c3230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3230tl c3230tr (by decide +kernel) c3230tl_closed c3230tr_closed
noncomputable def c3230 : VerifiedNonhalting4 := ⟨c3230M,
  GhostNGram.check_neverHalts c3230M c3230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3230t_closed)⟩
noncomputable def c3231M : Machine 4 := unpackMachine4 15148837577
noncomputable def c3231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc3c40cdc334cfcf3f3c3000c0c30f0f00f1
noncomputable def c3231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00ff03ff0fcffefff83fe33fbcfecffbc33
noncomputable def c3231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3231tl c3231tr
noncomputable def c3231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3231t⟩
theorem c3231tl_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tl.values = true := by
  decide +kernel
theorem c3231tr_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231tr.values = true := by
  decide +kernel
theorem c3231t_closed : every (GhostNGram.checkLocal c3231M c3231S 1) c3231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3231tl c3231tr (by decide +kernel) c3231tl_closed c3231tr_closed
noncomputable def c3231 : VerifiedNonhalting4 := ⟨c3231M,
  GhostNGram.check_neverHalts c3231M c3231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3231t_closed)⟩
noncomputable def c3232M : Machine 4 := unpackMachine4 15148869577
noncomputable def c3232tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c3f0303c0f030fc
noncomputable def c3232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe3ccfbf33e0c3f8303e003c4f0cdfc334333e
noncomputable def c3232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c3232tll c3232tlr
noncomputable def c3232trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330fff8fffeffffbf3fe00ff833fe3cff80ffe
noncomputable def c3232trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fffc3fc33ff3cffc30fffc3ccf03ffc0fcf0ff
noncomputable def c3232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c3232trl c3232trr
noncomputable def c3232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3232tl c3232tr
noncomputable def c3232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3232t⟩
theorem c3232tll_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tll.values = true := by
  decide +kernel
theorem c3232tlr_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tlr.values = true := by
  decide +kernel
theorem c3232tl_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c3232tll c3232tlr (by decide +kernel) c3232tll_closed c3232tlr_closed
theorem c3232trl_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232trl.values = true := by
  decide +kernel
theorem c3232trr_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232trr.values = true := by
  decide +kernel
theorem c3232tr_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c3232trl c3232trr (by decide +kernel) c3232trl_closed c3232trr_closed
theorem c3232t_closed : every (GhostNGram.checkLocal c3232M c3232S 2) c3232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3232tl c3232tr (by decide +kernel) c3232tl_closed c3232tr_closed
noncomputable def c3232 : VerifiedNonhalting4 := ⟨c3232M,
  GhostNGram.check_neverHalts c3232M c3232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3232t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
