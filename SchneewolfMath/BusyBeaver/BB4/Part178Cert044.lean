import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3986M : Machine 4 := unpackMachine4 10220933477
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 10220933497
noncomputable def c3987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cf4f3d30f83f100f40fc00c00f003c4c3d
noncomputable def c3987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3987tl c3987tr
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987tl_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tl.values = true := by
  decide +kernel
theorem c3987tr_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tr.values = true := by
  decide +kernel
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3987tl c3987tr (by decide +kernel) c3987tl_closed c3987tr_closed
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 10220933537
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03f00f100c00f00fc03f1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 10220933557
noncomputable def c3989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3989tl c3989tr
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989tl_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tl.values = true := by
  decide +kernel
theorem c3989tr_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989tr.values = true := by
  decide +kernel
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3989tl c3989tr (by decide +kernel) c3989tl_closed c3989tr_closed
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 10220933597
noncomputable def c3990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0fcfff3f0cff33f3cfc0f
noncomputable def c3990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3990tl c3990tr
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990tl_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tl.values = true := by
  decide +kernel
theorem c3990tr_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990tr.values = true := by
  decide +kernel
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3990tl c3990tr (by decide +kernel) c3990tl_closed c3990tr_closed
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 10220941217
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c00f10cf7c33
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 10221909217
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f80f100c03300cf4f3e
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 10223509217
noncomputable def c3993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e3cf40f23cf803d30f40f100c03f00fc433d
noncomputable def c3993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3993tl c3993tr
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993tl_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tl.values = true := by
  decide +kernel
theorem c3993tr_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993tr.values = true := by
  decide +kernel
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3993tl c3993tr (by decide +kernel) c3993tl_closed c3993tr_closed
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 10220957217
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f303cfcf3ffccf3ef0cc33d00c00f130fbf33
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 11501125217
noncomputable def c3995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf3e33f8ffe0c08c3e00c00f10fc433e
noncomputable def c3995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fc0ff3ccff3ffccccf
noncomputable def c3995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3995tl c3995tr
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995tl_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tl.values = true := by
  decide +kernel
theorem c3995tr_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995tr.values = true := by
  decide +kernel
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3995tl c3995tr (by decide +kernel) c3995tl_closed c3995tr_closed
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 11501765217
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0cc33e3cf830200c00f130fbf33
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 11501973217
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0c08f0230f800d00c003103c4c02
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 11502053217
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f8c3e0c08f020cf83f100f403100c00f003c4c02
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 11502581217
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdc334ccdc0370f100340cd00c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf3fcfc3333ccccf0cf8f3230f83323f34c32cccb33e
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 11502613217
noncomputable def c4000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f3433230f8ff000c033033c00f1
noncomputable def c4000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c4000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4000tl c4000tr
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000tl_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tl.values = true := by
  decide +kernel
theorem c4000tr_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000tr.values = true := by
  decide +kernel
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4000tl c4000tr (by decide +kernel) c4000tl_closed c4000tr_closed
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 11502661217
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83323ff7cfd0ff7ffdf0f7c3103c4cf000c3c303fc0cfd
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccfffccccf0f3ccf3f3cff3e0cf8f3ef0ccff3
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 11502693217
noncomputable def c4002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cc8c3e0cf80f10fc43f000c0cf03fc03fd
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff3f0cccf3f3cfc0f
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  decide +kernel
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 11502725217
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3ef3fbc3e0cf8f3e3fc433200c00f133c4c3e
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff3f0cccf3f3cfc0f
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 11503365217
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0cc33e3cf8cfe0fc433200c00f003c4c3e
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfffcfc0f33cfcf33fcff0f
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 11503525217
noncomputable def c4005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0cc33e3cf833200c00f130fbf33
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  decide +kernel
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 15342245277
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cc0ff03c700200c0c0cf030c3e
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 15343685277
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccf2f3c80f100c3c0cc0c8c3e
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 15343845277
noncomputable def c4008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e30cf0f1c0cb03e3333ccc00c0c0cf0300f1
noncomputable def c4008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff33cfcf303ffcff
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4008t⟩
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tl.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008tr.values = true := by
  decide +kernel
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 15340805337
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cfc0c00c000c30300f1
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 15340949357
noncomputable def c4010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef0ccc3d33f7c0c00c3c3003c4c3e
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  decide +kernel
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 15340949397
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef0ccc3f03c4cfd00c3c30f030c3e
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 15340869437
noncomputable def c4012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8ccdf334c3e33f3cfc00c3c30f0f00f1
noncomputable def c4012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcf3fcfbc3333cccff
noncomputable def c4012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4012tl c4012tr
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4012t⟩
theorem c4012tl_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tl.values = true := by
  decide +kernel
theorem c4012tr_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012tr.values = true := by
  decide +kernel
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4012tl c4012tr (by decide +kernel) c4012tl_closed c4012tr_closed
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 15340949437
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 15341445477
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc0230fbcfc00c3c3c33f00f1
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 15340805537
noncomputable def c4015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000c00ff0fc0f3f0fc
noncomputable def c4015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cff800f13fff3fffc03fc43ffe
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4015t⟩
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tl.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tr.values = true := by
  decide +kernel
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 15340949557
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c3c03c4c3e
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 15340869577
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e33f833ef334c3e3cfbcfc03c7c3c00c3c3033f0ccd
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccf3f3cfffe0ff8ffef0cfc3f
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 15340933577
noncomputable def c4018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f830fe3c3fbf0fd003c4f0fd0c0f8f3fcfc3f033fcfc0f00030fc0c0f03c3c3f3f3fc
noncomputable def c4018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff3c3fff03f0c3fff0ff3c0ccfffeffff80ffe3cffbf3fe0fff8f03f
noncomputable def c4018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c4018tl c4018tr
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4018t⟩
theorem c4018tl_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018tl.values = true := by
  decide +kernel
theorem c4018tr_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018tr.values = true := by
  decide +kernel
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 2) c4018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c4018tl c4018tr (by decide +kernel) c4018tl_closed c4018tr_closed
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 15340949577
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 16620997217
noncomputable def c4020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008c3ef034ccdf3370f133c4c3100c303003c7cf1
noncomputable def c4020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fc0cfc3333cccff
noncomputable def c4020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4020tl c4020tr
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4020t⟩
theorem c4020tl_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tl.values = true := by
  decide +kernel
theorem c4020tr_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tr.values = true := by
  decide +kernel
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4020tl c4020tr (by decide +kernel) c4020tl_closed c4020tr_closed
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 16622597217
noncomputable def c4021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c3203c70f100c3c3030c7c0d
noncomputable def c4021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fccfff0cccf3f3cfcff
noncomputable def c4021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4021tl c4021tr
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4021t⟩
theorem c4021tl_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tl.values = true := by
  decide +kernel
theorem c4021tr_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tr.values = true := by
  decide +kernel
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4021tl c4021tr (by decide +kernel) c4021tl_closed c4021tr_closed
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 16620853337
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc0f100c000c3033c0d
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 16620853357
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc00d00c0c0c03c7c0d
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 16620853437
noncomputable def c4024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f03433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c4024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcffcd30f83cd3337ccd3f34f3e
noncomputable def c4024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4024tl c4024tr
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024tl_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tl.values = true := by
  decide +kernel
theorem c4024tr_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tr.values = true := by
  decide +kernel
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4024tl c4024tr (by decide +kernel) c4024tl_closed c4024tr_closed
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 16620853537
noncomputable def c4025tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c4025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30dfc034fc0dff0340ff10f3f003fc003c4f00d
noncomputable def c4025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c4025tll c4025tlr
noncomputable def c4025trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff8303e0f0f833feff337f3cd3fc37ff0dfc337ffcd
noncomputable def c4025trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff0f3fcfcff3cffc30ff3f0ccf3333fcccf0ff
noncomputable def c4025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c4025trl c4025trr
noncomputable def c4025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c4025tl c4025tr
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4025t⟩
theorem c4025tll_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tll.values = true := by
  decide +kernel
theorem c4025tlr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tlr.values = true := by
  decide +kernel
theorem c4025tl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c4025tll c4025tlr (by decide +kernel) c4025tll_closed c4025tlr_closed
theorem c4025trl_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trl.values = true := by
  decide +kernel
theorem c4025trr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025trr.values = true := by
  decide +kernel
theorem c4025tr_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c4025trl c4025trr (by decide +kernel) c4025trl_closed c4025trr_closed
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 2) c4025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c4025tl c4025tr (by decide +kernel) c4025tl_closed c4025tr_closed
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 16620853557
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffcf333ffc3330f8f3efccc0cdf037f0d3cf00300cc0c3c03c7ccd
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 16622621217
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc37c0d0034c0d0c37ff000c7f3000c3c30f3c00f1
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffccf3230fbfcdf334fcd30c8f3e
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 16622637217
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd03c4cf100c3c30f0c7cf1
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3ff0fbc3330fc33f
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 16620893297
noncomputable def c4029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c30f033c3d
noncomputable def c4029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cccf3f3cfcff
noncomputable def c4029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4029tl c4029tr
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4029t⟩
theorem c4029tl_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tl.values = true := by
  decide +kernel
theorem c4029tr_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tr.values = true := by
  decide +kernel
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4029tl c4029tr (by decide +kernel) c4029tl_closed c4029tr_closed
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 16620893537
noncomputable def c4030tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff000f10fff3f3fc03ff0fffc0cff0f0fcfc3f00ff0000c3f030fc0f0f3fc
noncomputable def c4030tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff0c3fc3ffe3c0ccf0ff0c0fbf3fdffff4f0fd3c0f7f03dfc3f433fe
noncomputable def c4030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c4030tl c4030tr
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4030t⟩
theorem c4030tl_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030tl.values = true := by
  decide +kernel
theorem c4030tr_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030tr.values = true := by
  decide +kernel
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 2) c4030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c4030tl c4030tr (by decide +kernel) c4030tl_closed c4030tr_closed
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 16620933257
noncomputable def c4031tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c330fff00c330f3f0000c030f03c3c00ff0
noncomputable def c4031tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f7c03d3c0f40ff103f30ffcc003c4c03d
noncomputable def c4031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c4031tll c4031tlr
noncomputable def c4031trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff40ffdf3ff433fdfc3f403fdf0ff7f3fd
noncomputable def c4031trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf0330c0f833fe0fff830ff
noncomputable def c4031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c4031trl c4031trr
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4031t⟩
theorem c4031tll_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tll.values = true := by
  decide +kernel
theorem c4031tlr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tlr.values = true := by
  decide +kernel
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c4031tll c4031tlr (by decide +kernel) c4031tll_closed c4031tlr_closed
theorem c4031trl_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031trl.values = true := by
  decide +kernel
theorem c4031trr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031trr.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c4031trl c4031trr (by decide +kernel) c4031trl_closed c4031trr_closed
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 2) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 16620933337
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc00c030c33300f1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fff3330f8f3ef0cfcf3
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 16620933397
noncomputable def c4033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffcfccff0cffc3ef0ccf3ff0f4cf1f3c7ccc00c0ccc03c4c3e
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4033t⟩
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  decide +kernel
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 16620933437
noncomputable def c4034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffcfdf0f4cfd30fbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4034t⟩
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  decide +kernel
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 16620933537
noncomputable def c4035tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c4035tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cffbf3fdfc0f7f0fdffff43ffe
noncomputable def c4035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c4035tl c4035tr
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4035t⟩
theorem c4035tl_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035tl.values = true := by
  decide +kernel
theorem c4035tr_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035tr.values = true := by
  decide +kernel
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 2) c4035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c4035tl c4035tr (by decide +kernel) c4035tl_closed c4035tr_closed
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 16620933557
noncomputable def c4036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f7f0fd003c40ff13c0f4f3fc03ff030fc000c00ff03c3f0fffc
noncomputable def c4036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc303e0cff83ffd0cff7f3fdffff43ffe
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4036t⟩
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tl.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036tr.values = true := by
  decide +kernel
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 2) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 16620933577
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc3d00c0cfc03c4c3e
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 16620941217
noncomputable def c4038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff7f3fdfc3f403fd0cff7f03d0c3f40ff1000c000f13c0f4f0fd
noncomputable def c4038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf0330c3fcf0ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c4038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4038tl c4038tr
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4038t⟩
theorem c4038tl_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038tl.values = true := by
  decide +kernel
theorem c4038tr_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038tr.values = true := by
  decide +kernel
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 2) c4038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4038tl c4038tr (by decide +kernel) c4038tl_closed c4038tr_closed
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 16622709217
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 21740805237
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc3cc00c000c03300f1
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 21740829257
noncomputable def c4041tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3303cc30f33c3cc30fc3c3f0000c003f0c0fc003cc
noncomputable def c4041tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc4cff1f3fc43ff1c03c40ff13cf33f3cc003c70ff1
noncomputable def c4041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c4041tll c4041tlr
noncomputable def c4041trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccffb003e0c0f833fe30337c0cdfffc400cdc0334003e
noncomputable def c4041trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff0c3ff30ff3c3fc00fffcff830333c0cf00ff
noncomputable def c4041tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c4041trl c4041trr
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4041t⟩
theorem c4041tll_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tll.values = true := by
  decide +kernel
theorem c4041tlr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tlr.values = true := by
  decide +kernel
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c4041tll c4041tlr (by decide +kernel) c4041tll_closed c4041tlr_closed
theorem c4041trl_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041trl.values = true := by
  decide +kernel
theorem c4041trr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041trr.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c4041trl c4041trr (by decide +kernel) c4041trl_closed c4041trr_closed
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 2) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 21740853257
noncomputable def c4042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f80cd0f343cc00c033003c4f3e
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  decide +kernel
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 21740909257
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c40300f300fd
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 21740805277
noncomputable def c4044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f30c3cc30333c0cc00f33c3f00033303f0000c003f030fc300cc
noncomputable def c4044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cff10ffc40ff1c3fc4cff1fcf3000f10cf3333cc3cf3300f1
noncomputable def c4044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c4044tll c4044tlr
noncomputable def c4044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33feccffb00fe303fbc0fec00f8303e3ffc7fff1000f800fe
noncomputable def c4044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff00ff0c3ff30ff0c0ff303ffcff830333c0cc00ff
noncomputable def c4044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c4044trl c4044trr
noncomputable def c4044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c4044tl c4044tr
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4044t⟩
theorem c4044tll_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tll.values = true := by
  decide +kernel
theorem c4044tlr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tlr.values = true := by
  decide +kernel
theorem c4044tl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c4044tll c4044tlr (by decide +kernel) c4044tll_closed c4044tlr_closed
theorem c4044trl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trl.values = true := by
  decide +kernel
theorem c4044trr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trr.values = true := by
  decide +kernel
theorem c4044tr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c4044trl c4044trr (by decide +kernel) c4044trl_closed c4044trr_closed
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c4044tl c4044tr (by decide +kernel) c4044tl_closed c4044tr_closed
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 21740805337
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf83cc00c033003c7c33
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 21741765357
noncomputable def c4046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc40f130083cc00c000c0c30031
noncomputable def c4046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc333f08c3e3cfbf33
noncomputable def c4046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c4046tl c4046tr
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4046t⟩
theorem c4046tl_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046tl.values = true := by
  decide +kernel
theorem c4046tr_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046tr.values = true := by
  decide +kernel
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c4046tl c4046tr (by decide +kernel) c4046tl_closed c4046tr_closed
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 21743365357
noncomputable def c4047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3fc8c3ef0cc0f100c03cc0cc4cf2
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4047t⟩
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  decide +kernel
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 21743685357
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e0ffbc3303c4cf200c03cc0cc4ff2
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 21740965377
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc430233303cc00c00f00fc0fcc
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff33ccff333f8ffef0cfc3f
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 21741125377
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f10c08c3e0f30fcc00c03f033300f1
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff33ffbc3333cfc3f
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 21741285377
noncomputable def c4051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30f833e0f08302030803e03c43cc3f300cc00c03f033303f1
noncomputable def c4051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fccf33fccc330ff8ffef0cfc3f
noncomputable def c4051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4051tl c4051tr
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4051t⟩
theorem c4051tl_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tl.values = true := by
  decide +kernel
theorem c4051tr_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tr.values = true := by
  decide +kernel
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4051tl c4051tr (by decide +kernel) c4051tl_closed c4051tr_closed
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 21741445377
noncomputable def c4052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0cc0f30fcc30200c03cc03c4c3e
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4052t⟩
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  decide +kernel
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 21741765377
noncomputable def c4053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03cc0c0bc33
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4053t⟩
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  decide +kernel
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 21742085377
noncomputable def c4054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc30230f80f100c03cc0008f3e
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  decide +kernel
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 21742245377
noncomputable def c4055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f300ccc3e3cf80f100c03cc0c0bc33
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4055t⟩
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  decide +kernel
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 21742725377
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf83320fc4ff130f80f13f33fccf3300300fc0ccc0f30cf1
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcfff3cfc3333ccffe33fbcfefff8ff3
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 21742885377
noncomputable def c4057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf8ff20cc8cf230f80f13f33fccf3300300fc0ccc0f303f1
noncomputable def c4057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcfff3cfc3333ccffe33fbcfefff8ff3
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4057t⟩
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  decide +kernel
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 21743045377
noncomputable def c4058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f10cc8c3e0f30fcc00c03f033300f1
noncomputable def c4058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff33ffbc3333cfc3f
noncomputable def c4058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4058tl c4058tr
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4058t⟩
theorem c4058tl_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tl.values = true := by
  decide +kernel
theorem c4058tr_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058tr.values = true := by
  decide +kernel
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4058tl c4058tr (by decide +kernel) c4058tl_closed c4058tr_closed
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 21743365377
noncomputable def c4059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f8c3e0fc43320cf83cc3f303f000c00f033300f1
noncomputable def c4059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcccf3f0cff33f3cfc3f
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4059t⟩
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tl.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tr.values = true := by
  decide +kernel
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 21743525377
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03cc0ccbc33
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 21743685377
noncomputable def c4061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f80f20fc80f100c03cc0cc8f3e
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  decide +kernel
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 21743845377
noncomputable def c4062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff3f0ccc3e3cf80f100c03cc0ccbf33
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4062t⟩
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  decide +kernel
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 21740805397
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf3ef0cc0f100c03cc30fbf33
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 21740869437
noncomputable def c4064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ef334c3e0fc7ffc03c4ccd0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c4064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcccf3f3ccffefcf8cfef0cfff3
noncomputable def c4064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4064tl c4064tr
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4064t⟩
theorem c4064tl_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tl.values = true := by
  decide +kernel
theorem c4064tr_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064tr.values = true := by
  decide +kernel
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4064tl c4064tr (by decide +kernel) c4064tl_closed c4064tr_closed
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 21740949437
noncomputable def c4065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c4065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef3f4c3e0ffbffe
noncomputable def c4065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4065tl c4065tr
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4065t⟩
theorem c4065tl_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tl.values = true := by
  decide +kernel
theorem c4065tr_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tr.values = true := by
  decide +kernel
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4065tl c4065tr (by decide +kernel) c4065tl_closed c4065tr_closed
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 21740829457
noncomputable def c4066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff0c3ff30330c0f803fe3c0cc30cd03f3403fc000c033f0003c4c03e
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4066t⟩
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 2) c4066t.values = true := by
  decide +kernel
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 21740853457
noncomputable def c4067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3f3c00c033c3cf03fc
noncomputable def c4067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3ef3c4ccdf337c3e
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4067t⟩
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tl.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tr.values = true := by
  decide +kernel
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 21740869457
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f833e3f34ccdf337fcd0fc4ffc03c4cfc00c03f00ff3c0d
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc3333f8ffe33cfff3
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 21740909457
noncomputable def c4069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc0f133f4ffc00c03fcfff3cfd
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4069t⟩
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  decide +kernel
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 21740949457
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c03fc03c4c3e
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 21740805477
noncomputable def c4071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3303c4ffcfff3cfc00c0cfc0ff0c3e
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4071t⟩
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  decide +kernel
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 21740805497
noncomputable def c4072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff03c40300ff0c3e
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4072t⟩
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  decide +kernel
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 21740805537
noncomputable def c4073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfff0cccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff0c3e
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4073t⟩
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  decide +kernel
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 21740965577
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc0f100c00fc0ff03c2
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 21741285577
noncomputable def c4075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ffbc3330fc3c230f83fc00c00fc03c40fe
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4075t⟩
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  decide +kernel
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 21741445577
noncomputable def c4076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f10f08c3e0ff0ffc00c03f033f00f1
noncomputable def c4076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c4076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4076tl c4076tr
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076tl_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tl.values = true := by
  decide +kernel
theorem c4076tr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tr.values = true := by
  decide +kernel
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4076tl c4076tr (by decide +kernel) c4076tl_closed c4076tr_closed
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 21741765577
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc3c230f83fc00c033003c4f3e
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 21742085577
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330f83020f080f100c03fc0008f3e
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 21742245577
noncomputable def c4079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfff3cff3303cc3f3f0ccc3e3cf80f100c03fc0f08333
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4079t⟩
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  decide +kernel
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 21742565577
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e0ffbc333ff00f100c0cfc0ff03f2
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 21742885577
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3ffbc3333fccfe0fc8c3e3ff003033f03fc03c43fe
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 21743045577
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fc3f200c03fc03c4c3e
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 21743365577
noncomputable def c4083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c4083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tl.values = true := by
  decide +kernel
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tr.values = true := by
  decide +kernel
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 21743525577
noncomputable def c4084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10fc8ffc00c0cfc0ff00f1
noncomputable def c4084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4084tl c4084tr
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084tl_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tl.values = true := by
  decide +kernel
theorem c4084tr_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tr.values = true := by
  decide +kernel
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4084tl c4084tr (by decide +kernel) c4084tl_closed c4084tr_closed
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 21743685577
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c40300ff03f2
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 21743845577
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3f200c03fc03c4c3e
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 21740805597
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f303c40300ff0c3e
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 23020813257
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ef0cc00d00c00cc03c43cd
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 23020813457
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3ecf34fcdff37c3e
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 23020813477
noncomputable def c4090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30fbc3303c403003f03cd
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  decide +kernel
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 23020981217
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337cf100340cd03c70f100c303000c4cf1
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fcc02cf34fcdff34c3e
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 23022581217
noncomputable def c4092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30fbc33cf34ccd0f34c32c0370f1003403100c3c3003c40cd
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4092t⟩
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  decide +kernel
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 23020853217
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf80f100c03300f37c33
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 23021829217
noncomputable def c4094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc3e3cf83cd00c00f10c0bc33
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  decide +kernel
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 23023429217
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 23020893477
noncomputable def c4096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc3fd3ff7cfc00c0cfc03c7ffd
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4096t⟩
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  decide +kernel
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 23021061217
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc3e3ff7ffdf00bc3e
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 23022661217
noncomputable def c4098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c8ffdfff4c3ef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4098t⟩
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  decide +kernel
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 23021909217
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffcf3f0cff33ffcc3c230f80f100c03300ff4f3e
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 23023509217
noncomputable def c4100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd0fc83f100c03f003c4cfd
noncomputable def c4100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c4100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4100tl c4100tr
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100tl_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tl.values = true := by
  decide +kernel
theorem c4100tr_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tr.values = true := by
  decide +kernel
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4100tl c4100tr (by decide +kernel) c4100tl_closed c4100tr_closed
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 24300805217
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff30f803003c43fe
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
