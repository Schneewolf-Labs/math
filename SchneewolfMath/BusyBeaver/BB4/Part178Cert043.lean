import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3813M : Machine 4 := unpackMachine4 21676813297
noncomputable def c3813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ffc3ff0ccc3e33f803f0fc4ccc03c4cf000c00f003303cd
noncomputable def c3813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3813t⟩
theorem c3813t_closed : every (GhostNGram.checkLocal c3813M c3813S 1) c3813t.values = true := by
  decide +kernel
noncomputable def c3813 : VerifiedNonhalting4 := ⟨c3813M,
  GhostNGram.check_neverHalts c3813M c3813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3813t_closed)⟩
noncomputable def c3814M : Machine 4 := unpackMachine4 21676853297
noncomputable def c3814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0f34c3e3cf8ccc3f30cf000c03303fc00f1
noncomputable def c3814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fffffff3fc3ffcffc0ffc3ffccfcf3ffcf33f
noncomputable def c3814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3814tl c3814tr
noncomputable def c3814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3814t⟩
theorem c3814tl_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tl.values = true := by
  decide +kernel
theorem c3814tr_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814tr.values = true := by
  decide +kernel
theorem c3814t_closed : every (GhostNGram.checkLocal c3814M c3814S 1) c3814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3814tl c3814tr (by decide +kernel) c3814tl_closed c3814tr_closed
noncomputable def c3814 : VerifiedNonhalting4 := ⟨c3814M,
  GhostNGram.check_neverHalts c3814M c3814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3814t_closed)⟩
noncomputable def c3815M : Machine 4 := unpackMachine4 21676893297
noncomputable def c3815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef0cf03f03c43fd00c0cf03330c3e
noncomputable def c3815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3815t⟩
theorem c3815t_closed : every (GhostNGram.checkLocal c3815M c3815S 1) c3815t.values = true := by
  decide +kernel
noncomputable def c3815 : VerifiedNonhalting4 := ⟨c3815M,
  GhostNGram.check_neverHalts c3815M c3815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3815t_closed)⟩
noncomputable def c3816M : Machine 4 := unpackMachine4 21676805337
noncomputable def c3816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf8fcc00c030c33300f1
noncomputable def c3816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3816tl c3816tr
noncomputable def c3816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3816t⟩
theorem c3816tl_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tl.values = true := by
  decide +kernel
theorem c3816tr_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816tr.values = true := by
  decide +kernel
theorem c3816t_closed : every (GhostNGram.checkLocal c3816M c3816S 1) c3816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3816tl c3816tr (by decide +kernel) c3816tl_closed c3816tr_closed
noncomputable def c3816 : VerifiedNonhalting4 := ⟨c3816M,
  GhostNGram.check_neverHalts c3816M c3816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3816t_closed)⟩
noncomputable def c3817M : Machine 4 := unpackMachine4 21676813357
noncomputable def c3817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c43f100c00f0333030d
noncomputable def c3817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3817t⟩
theorem c3817t_closed : every (GhostNGram.checkLocal c3817M c3817S 1) c3817t.values = true := by
  decide +kernel
noncomputable def c3817 : VerifiedNonhalting4 := ⟨c3817M,
  GhostNGram.check_neverHalts c3817M c3817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3817t_closed)⟩
noncomputable def c3818M : Machine 4 := unpackMachine4 21676821357
noncomputable def c3818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef0cc30d00c0ccc03c4c3e
noncomputable def c3818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3818t⟩
theorem c3818t_closed : every (GhostNGram.checkLocal c3818M c3818S 1) c3818t.values = true := by
  decide +kernel
noncomputable def c3818 : VerifiedNonhalting4 := ⟨c3818M,
  GhostNGram.check_neverHalts c3818M c3818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3818t_closed)⟩
noncomputable def c3819M : Machine 4 := unpackMachine4 21676853357
noncomputable def c3819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf80f100c0ccc3f3030d
noncomputable def c3819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3819tl c3819tr
noncomputable def c3819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3819t⟩
theorem c3819tl_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tl.values = true := by
  decide +kernel
theorem c3819tr_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819tr.values = true := by
  decide +kernel
theorem c3819t_closed : every (GhostNGram.checkLocal c3819M c3819S 1) c3819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3819tl c3819tr (by decide +kernel) c3819tl_closed c3819tr_closed
noncomputable def c3819 : VerifiedNonhalting4 := ⟨c3819M,
  GhostNGram.check_neverHalts c3819M c3819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3819t_closed)⟩
noncomputable def c3820M : Machine 4 := unpackMachine4 21676893357
noncomputable def c3820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c433d00c0cf033303fd
noncomputable def c3820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3820t⟩
theorem c3820t_closed : every (GhostNGram.checkLocal c3820M c3820S 1) c3820t.values = true := by
  decide +kernel
noncomputable def c3820 : VerifiedNonhalting4 := ⟨c3820M,
  GhostNGram.check_neverHalts c3820M c3820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3820t_closed)⟩
noncomputable def c3821M : Machine 4 := unpackMachine4 21676901357
noncomputable def c3821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc33f0fbf3d30f8cfe0cf4cf1f3c7ccc00c0ccc03c4f3d
noncomputable def c3821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3821t⟩
theorem c3821t_closed : every (GhostNGram.checkLocal c3821M c3821S 1) c3821t.values = true := by
  decide +kernel
noncomputable def c3821 : VerifiedNonhalting4 := ⟨c3821M,
  GhostNGram.check_neverHalts c3821M c3821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3821t_closed)⟩
noncomputable def c3822M : Machine 4 := unpackMachine4 21676933357
noncomputable def c3822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc433d30f8fcc00c00f033300f1
noncomputable def c3822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33ffbc33fccfff3
noncomputable def c3822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3822tl c3822tr
noncomputable def c3822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3822t⟩
theorem c3822tl_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tl.values = true := by
  decide +kernel
theorem c3822tr_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822tr.values = true := by
  decide +kernel
theorem c3822t_closed : every (GhostNGram.checkLocal c3822M c3822S 1) c3822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3822tl c3822tr (by decide +kernel) c3822tl_closed c3822tr_closed
noncomputable def c3822 : VerifiedNonhalting4 := ⟨c3822M,
  GhostNGram.check_neverHalts c3822M c3822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3822t_closed)⟩
noncomputable def c3823M : Machine 4 := unpackMachine4 21676941357
noncomputable def c3823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e3cf80f100c0ccc3f3033d
noncomputable def c3823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3823tl c3823tr
noncomputable def c3823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3823t⟩
theorem c3823tl_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tl.values = true := by
  decide +kernel
theorem c3823tr_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823tr.values = true := by
  decide +kernel
theorem c3823t_closed : every (GhostNGram.checkLocal c3823M c3823S 1) c3823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3823tl c3823tr (by decide +kernel) c3823tl_closed c3823tr_closed
noncomputable def c3823 : VerifiedNonhalting4 := ⟨c3823M,
  GhostNGram.check_neverHalts c3823M c3823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3823t_closed)⟩
noncomputable def c3824M : Machine 4 := unpackMachine4 21677125377
noncomputable def c3824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830230f833e3f300f100c0ccc0f303f1
noncomputable def c3824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcff33ffbc3333cfc3f
noncomputable def c3824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3824tl c3824tr
noncomputable def c3824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3824t⟩
theorem c3824tl_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tl.values = true := by
  decide +kernel
theorem c3824tr_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824tr.values = true := by
  decide +kernel
theorem c3824t_closed : every (GhostNGram.checkLocal c3824M c3824S 1) c3824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3824tl c3824tr (by decide +kernel) c3824tl_closed c3824tr_closed
noncomputable def c3824 : VerifiedNonhalting4 := ⟨c3824M,
  GhostNGram.check_neverHalts c3824M c3824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3824t_closed)⟩
noncomputable def c3825M : Machine 4 := unpackMachine4 21677445377
noncomputable def c3825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8c3e0c083c20cf8fcc03c4ccc00c03f00f303f1
noncomputable def c3825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcff3f0fccf3f0cc0f30fcc0ff
noncomputable def c3825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3825tl c3825tr
noncomputable def c3825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3825t⟩
theorem c3825tl_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tl.values = true := by
  decide +kernel
theorem c3825tr_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825tr.values = true := by
  decide +kernel
theorem c3825t_closed : every (GhostNGram.checkLocal c3825M c3825S 1) c3825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3825tl c3825tr (by decide +kernel) c3825tl_closed c3825tr_closed
noncomputable def c3825 : VerifiedNonhalting4 := ⟨c3825M,
  GhostNGram.check_neverHalts c3825M c3825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3825t_closed)⟩
noncomputable def c3826M : Machine 4 := unpackMachine4 21677765377
noncomputable def c3826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f80f10c083cc00c0ccc3f30c3e
noncomputable def c3826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3826tl c3826tr
noncomputable def c3826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3826t⟩
theorem c3826tl_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tl.values = true := by
  decide +kernel
theorem c3826tr_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826tr.values = true := by
  decide +kernel
theorem c3826t_closed : every (GhostNGram.checkLocal c3826M c3826S 1) c3826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3826tl c3826tr (by decide +kernel) c3826tl_closed c3826tr_closed
noncomputable def c3826 : VerifiedNonhalting4 := ⟨c3826M,
  GhostNGram.check_neverHalts c3826M c3826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3826t_closed)⟩
noncomputable def c3827M : Machine 4 := unpackMachine4 21678245377
noncomputable def c3827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8f3e30f833e33f80f10c083cc00c0ccc3f300c2
noncomputable def c3827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3ffcf33fcff33f0cc33333cfff3
noncomputable def c3827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3827tl c3827tr
noncomputable def c3827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3827t⟩
theorem c3827tl_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tl.values = true := by
  decide +kernel
theorem c3827tr_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827tr.values = true := by
  decide +kernel
theorem c3827t_closed : every (GhostNGram.checkLocal c3827M c3827S 1) c3827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3827tl c3827tr (by decide +kernel) c3827tl_closed c3827tr_closed
noncomputable def c3827 : VerifiedNonhalting4 := ⟨c3827M,
  GhostNGram.check_neverHalts c3827M c3827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3827t_closed)⟩
noncomputable def c3828M : Machine 4 := unpackMachine4 21678725377
noncomputable def c3828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30f8ff10ccbc3e03c4fccff33ccc00c0ccc0f30cf1
noncomputable def c3828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffff3f0ffcfff3cfc3333ccffef3f83fefff8ff3
noncomputable def c3828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3828tl c3828tr
noncomputable def c3828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3828t⟩
theorem c3828tl_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tl.values = true := by
  decide +kernel
theorem c3828tr_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828tr.values = true := by
  decide +kernel
theorem c3828t_closed : every (GhostNGram.checkLocal c3828M c3828S 1) c3828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3828tl c3828tr (by decide +kernel) c3828tl_closed c3828tr_closed
noncomputable def c3828 : VerifiedNonhalting4 := ⟨c3828M,
  GhostNGram.check_neverHalts c3828M c3828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3828t_closed)⟩
noncomputable def c3829M : Machine 4 := unpackMachine4 21679365377
noncomputable def c3829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff833e0cc8c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c3829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c3829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3829tl c3829tr
noncomputable def c3829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3829t⟩
theorem c3829tl_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tl.values = true := by
  decide +kernel
theorem c3829tr_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829tr.values = true := by
  decide +kernel
theorem c3829t_closed : every (GhostNGram.checkLocal c3829M c3829S 1) c3829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3829tl c3829tr (by decide +kernel) c3829tl_closed c3829tr_closed
noncomputable def c3829 : VerifiedNonhalting4 := ⟨c3829M,
  GhostNGram.check_neverHalts c3829M c3829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3829t_closed)⟩
noncomputable def c3830M : Machine 4 := unpackMachine4 21679525377
noncomputable def c3830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f80f10cc83cc00c0ccc3f30c3e
noncomputable def c3830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3830tl c3830tr
noncomputable def c3830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3830t⟩
theorem c3830tl_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tl.values = true := by
  decide +kernel
theorem c3830tr_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830tr.values = true := by
  decide +kernel
theorem c3830t_closed : every (GhostNGram.checkLocal c3830M c3830S 1) c3830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3830tl c3830tr (by decide +kernel) c3830tl_closed c3830tr_closed
noncomputable def c3830 : VerifiedNonhalting4 := ⟨c3830M,
  GhostNGram.check_neverHalts c3830M c3830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3830t_closed)⟩
noncomputable def c3831M : Machine 4 := unpackMachine4 21679845377
noncomputable def c3831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8f3e30f833e33f80f10cc83cc00c0ccc3f303f2
noncomputable def c3831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fff3ff3fc3f33fcccf3fccc0f3f3cfff3
noncomputable def c3831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3831tl c3831tr
noncomputable def c3831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3831t⟩
theorem c3831tl_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tl.values = true := by
  decide +kernel
theorem c3831tr_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831tr.values = true := by
  decide +kernel
theorem c3831t_closed : every (GhostNGram.checkLocal c3831M c3831S 1) c3831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3831tl c3831tr (by decide +kernel) c3831tl_closed c3831tr_closed
noncomputable def c3831 : VerifiedNonhalting4 := ⟨c3831M,
  GhostNGram.check_neverHalts c3831M c3831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3831t_closed)⟩
noncomputable def c3832M : Machine 4 := unpackMachine4 21676805397
noncomputable def c3832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc4c3e3cf8fcc00c00f033300f1
noncomputable def c3832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3832tl c3832tr
noncomputable def c3832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3832t⟩
theorem c3832tl_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tl.values = true := by
  decide +kernel
theorem c3832tr_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832tr.values = true := by
  decide +kernel
theorem c3832t_closed : every (GhostNGram.checkLocal c3832M c3832S 1) c3832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3832tl c3832tr (by decide +kernel) c3832tl_closed c3832tr_closed
noncomputable def c3832 : VerifiedNonhalting4 := ⟨c3832M,
  GhostNGram.check_neverHalts c3832M c3832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3832t_closed)⟩
noncomputable def c3833M : Machine 4 := unpackMachine4 21676869437
noncomputable def c3833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf8ccdfff00f1f337cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cfcf3f0fcffefffbcfefcf8cfe0ffbc33
noncomputable def c3833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3833tl c3833tr
noncomputable def c3833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3833t⟩
theorem c3833tl_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tl.values = true := by
  decide +kernel
theorem c3833tr_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833tr.values = true := by
  decide +kernel
theorem c3833t_closed : every (GhostNGram.checkLocal c3833M c3833S 1) c3833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3833tl c3833tr (by decide +kernel) c3833tl_closed c3833tr_closed
noncomputable def c3833 : VerifiedNonhalting4 := ⟨c3833M,
  GhostNGram.check_neverHalts c3833M c3833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3833t_closed)⟩
noncomputable def c3834M : Machine 4 := unpackMachine4 21676877437
noncomputable def c3834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c3834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10fc4ffc03f0cfcf3f3ffc
noncomputable def c3834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3834tll c3834tlr
noncomputable def c3834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefff8f3e3f37fcd30f8cfe
noncomputable def c3834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c3834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3834trl c3834trr
noncomputable def c3834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3834tl c3834tr
noncomputable def c3834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3834t⟩
theorem c3834tll_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tll.values = true := by
  decide +kernel
theorem c3834tlr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tlr.values = true := by
  decide +kernel
theorem c3834tl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3834tll c3834tlr (by decide +kernel) c3834tll_closed c3834tlr_closed
theorem c3834trl_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834trl.values = true := by
  decide +kernel
theorem c3834trr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834trr.values = true := by
  decide +kernel
theorem c3834tr_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3834trl c3834trr (by decide +kernel) c3834trl_closed c3834trr_closed
theorem c3834t_closed : every (GhostNGram.checkLocal c3834M c3834S 1) c3834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3834tl c3834tr (by decide +kernel) c3834tl_closed c3834tr_closed
noncomputable def c3834 : VerifiedNonhalting4 := ⟨c3834M,
  GhostNGram.check_neverHalts c3834M c3834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3834t_closed)⟩
noncomputable def c3835M : Machine 4 := unpackMachine4 21676949437
noncomputable def c3835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffe30f8cfef3fbffe
noncomputable def c3835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3835tl c3835tr
noncomputable def c3835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3835t⟩
theorem c3835tl_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tl.values = true := by
  decide +kernel
theorem c3835tr_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835tr.values = true := by
  decide +kernel
theorem c3835t_closed : every (GhostNGram.checkLocal c3835M c3835S 1) c3835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3835tl c3835tr (by decide +kernel) c3835tl_closed c3835tr_closed
noncomputable def c3835 : VerifiedNonhalting4 := ⟨c3835M,
  GhostNGram.check_neverHalts c3835M c3835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3835t_closed)⟩
noncomputable def c3836M : Machine 4 := unpackMachine4 21676957437
noncomputable def c3836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ff3fc3fff3f8ffef3f4c3e33fbc33
noncomputable def c3836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3836tl c3836tr
noncomputable def c3836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3836t⟩
theorem c3836tl_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tl.values = true := by
  decide +kernel
theorem c3836tr_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836tr.values = true := by
  decide +kernel
theorem c3836t_closed : every (GhostNGram.checkLocal c3836M c3836S 1) c3836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3836tl c3836tr (by decide +kernel) c3836tl_closed c3836tr_closed
noncomputable def c3836 : VerifiedNonhalting4 := ⟨c3836M,
  GhostNGram.check_neverHalts c3836M c3836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3836t_closed)⟩
noncomputable def c3837M : Machine 4 := unpackMachine4 21676877457
noncomputable def c3837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0ccc3e33f803f30340f10fc40fc00c00f033f3c0d
noncomputable def c3837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3837t⟩
theorem c3837t_closed : every (GhostNGram.checkLocal c3837M c3837S 1) c3837t.values = true := by
  decide +kernel
noncomputable def c3837 : VerifiedNonhalting4 := ⟨c3837M,
  GhostNGram.check_neverHalts c3837M c3837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3837t_closed)⟩
noncomputable def c3838M : Machine 4 := unpackMachine4 21676957457
noncomputable def c3838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff43f1f0f4cfd0ff0ffc00c03f033f00f1
noncomputable def c3838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f30f8cfe3ff8cff
noncomputable def c3838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3838tl c3838tr
noncomputable def c3838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3838t⟩
theorem c3838tl_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tl.values = true := by
  decide +kernel
theorem c3838tr_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838tr.values = true := by
  decide +kernel
theorem c3838t_closed : every (GhostNGram.checkLocal c3838M c3838S 1) c3838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3838tl c3838tr (by decide +kernel) c3838tl_closed c3838tr_closed
noncomputable def c3838 : VerifiedNonhalting4 := ⟨c3838M,
  GhostNGram.check_neverHalts c3838M c3838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3838t_closed)⟩
noncomputable def c3839M : Machine 4 := unpackMachine4 21676805537
noncomputable def c3839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f0fc4ffc03c4cfc00c03f00ff0c3e
noncomputable def c3839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3839t⟩
theorem c3839t_closed : every (GhostNGram.checkLocal c3839M c3839S 1) c3839t.values = true := by
  decide +kernel
noncomputable def c3839 : VerifiedNonhalting4 := ⟨c3839M,
  GhostNGram.check_neverHalts c3839M c3839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3839t_closed)⟩
noncomputable def c3840M : Machine 4 := unpackMachine4 21677445577
noncomputable def c3840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f10f08c3e0ff0ffc00c03f033f00f1
noncomputable def c3840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c3840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3840tl c3840tr
noncomputable def c3840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3840t⟩
theorem c3840tl_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tl.values = true := by
  decide +kernel
theorem c3840tr_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840tr.values = true := by
  decide +kernel
theorem c3840t_closed : every (GhostNGram.checkLocal c3840M c3840S 1) c3840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3840tl c3840tr (by decide +kernel) c3840tl_closed c3840tr_closed
noncomputable def c3840 : VerifiedNonhalting4 := ⟨c3840M,
  GhostNGram.check_neverHalts c3840M c3840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3840t_closed)⟩
noncomputable def c3841M : Machine 4 := unpackMachine4 21677765577
noncomputable def c3841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e0ff0ffc00c033033f00f1
noncomputable def c3841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c3841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3841tl c3841tr
noncomputable def c3841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3841t⟩
theorem c3841tl_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tl.values = true := by
  decide +kernel
theorem c3841tr_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841tr.values = true := by
  decide +kernel
theorem c3841t_closed : every (GhostNGram.checkLocal c3841M c3841S 1) c3841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3841tl c3841tr (by decide +kernel) c3841tl_closed c3841tr_closed
noncomputable def c3841 : VerifiedNonhalting4 := ⟨c3841M,
  GhostNGram.check_neverHalts c3841M c3841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3841t_closed)⟩
noncomputable def c3842M : Machine 4 := unpackMachine4 21678245577
noncomputable def c3842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e3ff00f100c0cfc0ff00c2
noncomputable def c3842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff3f0cc333fccfc3f
noncomputable def c3842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3842tl c3842tr
noncomputable def c3842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3842t⟩
theorem c3842tl_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tl.values = true := by
  decide +kernel
theorem c3842tr_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842tr.values = true := by
  decide +kernel
theorem c3842t_closed : every (GhostNGram.checkLocal c3842M c3842S 1) c3842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3842tl c3842tr (by decide +kernel) c3842tl_closed c3842tr_closed
noncomputable def c3842 : VerifiedNonhalting4 := ⟨c3842M,
  GhostNGram.check_neverHalts c3842M c3842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3842t_closed)⟩
noncomputable def c3843M : Machine 4 := unpackMachine4 21679365577
noncomputable def c3843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3843tl c3843tr
noncomputable def c3843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3843t⟩
theorem c3843tl_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tl.values = true := by
  decide +kernel
theorem c3843tr_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843tr.values = true := by
  decide +kernel
theorem c3843t_closed : every (GhostNGram.checkLocal c3843M c3843S 1) c3843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3843tl c3843tr (by decide +kernel) c3843tl_closed c3843tr_closed
noncomputable def c3843 : VerifiedNonhalting4 := ⟨c3843M,
  GhostNGram.check_neverHalts c3843M c3843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3843t_closed)⟩
noncomputable def c3844M : Machine 4 := unpackMachine4 21679525577
noncomputable def c3844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10fc8ffc00c0cfc0ff00f1
noncomputable def c3844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3844tl c3844tr
noncomputable def c3844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3844t⟩
theorem c3844tl_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tl.values = true := by
  decide +kernel
theorem c3844tr_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844tr.values = true := by
  decide +kernel
theorem c3844t_closed : every (GhostNGram.checkLocal c3844M c3844S 1) c3844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3844tl c3844tr (by decide +kernel) c3844tl_closed c3844tr_closed
noncomputable def c3844 : VerifiedNonhalting4 := ⟨c3844M,
  GhostNGram.check_neverHalts c3844M c3844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3844t_closed)⟩
noncomputable def c3845M : Machine 4 := unpackMachine4 21679845577
noncomputable def c3845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3f30ffbc33f0fc3f230f83fc00c0cfc03c4cfe
noncomputable def c3845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3845t⟩
theorem c3845t_closed : every (GhostNGram.checkLocal c3845M c3845S 1) c3845t.values = true := by
  decide +kernel
noncomputable def c3845 : VerifiedNonhalting4 := ⟨c3845M,
  GhostNGram.check_neverHalts c3845M c3845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3845t_closed)⟩
noncomputable def c3846M : Machine 4 := unpackMachine4 21676805597
noncomputable def c3846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff30f80f10fc4cfc00c03f03ff0cfe
noncomputable def c3846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3846t⟩
theorem c3846t_closed : every (GhostNGram.checkLocal c3846M c3846S 1) c3846t.values = true := by
  decide +kernel
noncomputable def c3846 : VerifiedNonhalting4 := ⟨c3846M,
  GhostNGram.check_neverHalts c3846M c3846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3846t_closed)⟩
noncomputable def c3847M : Machine 4 := unpackMachine4 22956853257
noncomputable def c3847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef0ccccd00c030c03c4c3e
noncomputable def c3847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3847t⟩
theorem c3847t_closed : every (GhostNGram.checkLocal c3847M c3847S 1) c3847t.values = true := by
  decide +kernel
noncomputable def c3847 : VerifiedNonhalting4 := ⟨c3847M,
  GhostNGram.check_neverHalts c3847M c3847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3847t_closed)⟩
noncomputable def c3848M : Machine 4 := unpackMachine4 22956853457
noncomputable def c3848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc33f0fbccd30f8cfef3c40f133c4f3c00c033cfcf0ccd
noncomputable def c3848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3848t⟩
theorem c3848t_closed : every (GhostNGram.checkLocal c3848M c3848S 1) c3848t.values = true := by
  decide +kernel
noncomputable def c3848 : VerifiedNonhalting4 := ⟨c3848M,
  GhostNGram.check_neverHalts c3848M c3848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3848t_closed)⟩
noncomputable def c3849M : Machine 4 := unpackMachine4 22957021217
noncomputable def c3849tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf100c40f133c70f000c3030ccc33f0
noncomputable def c3849tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3337c0dffc400d303430d
noncomputable def c3849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3849tll c3849tlr
noncomputable def c3849trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3eff34c023c0bc3e
noncomputable def c3849trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3fffbc33fccfff3
noncomputable def c3849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3849trl c3849trr
noncomputable def c3849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3849tl c3849tr
noncomputable def c3849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3849t⟩
theorem c3849tll_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tll.values = true := by
  decide +kernel
theorem c3849tlr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tlr.values = true := by
  decide +kernel
theorem c3849tl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3849tll c3849tlr (by decide +kernel) c3849tll_closed c3849tlr_closed
theorem c3849trl_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849trl.values = true := by
  decide +kernel
theorem c3849trr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849trr.values = true := by
  decide +kernel
theorem c3849tr_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3849trl c3849trr (by decide +kernel) c3849trl_closed c3849trr_closed
theorem c3849t_closed : every (GhostNGram.checkLocal c3849M c3849S 1) c3849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3849tl c3849tr (by decide +kernel) c3849tl_closed c3849tr_closed
noncomputable def c3849 : VerifiedNonhalting4 := ⟨c3849M,
  GhostNGram.check_neverHalts c3849M c3849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3849t_closed)⟩
noncomputable def c3850M : Machine 4 := unpackMachine4 22958621217
noncomputable def c3850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f320c34ccd3f37ff000c7f3000c3c30f3c00f1
noncomputable def c3850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff333cf8cfe3ffbcf3
noncomputable def c3850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3850tl c3850tr
noncomputable def c3850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3850t⟩
theorem c3850tl_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tl.values = true := by
  decide +kernel
theorem c3850tr_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850tr.values = true := by
  decide +kernel
theorem c3850t_closed : every (GhostNGram.checkLocal c3850M c3850S 1) c3850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3850tl c3850tr (by decide +kernel) c3850tl_closed c3850tr_closed
noncomputable def c3850 : VerifiedNonhalting4 := ⟨c3850M,
  GhostNGram.check_neverHalts c3850M c3850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3850t_closed)⟩
noncomputable def c3851M : Machine 4 := unpackMachine4 22957829217
noncomputable def c3851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe0cf8f3e33f8fcd0c08ccd00c00f10f34c3e
noncomputable def c3851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfff3fccccf3f3cfc3f
noncomputable def c3851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3851tl c3851tr
noncomputable def c3851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3851t⟩
theorem c3851tl_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tl.values = true := by
  decide +kernel
theorem c3851tr_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851tr.values = true := by
  decide +kernel
theorem c3851t_closed : every (GhostNGram.checkLocal c3851M c3851S 1) c3851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3851tl c3851tr (by decide +kernel) c3851tl_closed c3851tr_closed
noncomputable def c3851 : VerifiedNonhalting4 := ⟨c3851M,
  GhostNGram.check_neverHalts c3851M c3851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3851t_closed)⟩
noncomputable def c3852M : Machine 4 := unpackMachine4 22959429217
noncomputable def c3852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c3852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c3852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3852tl c3852tr
noncomputable def c3852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3852t⟩
theorem c3852tl_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tl.values = true := by
  decide +kernel
theorem c3852tr_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852tr.values = true := by
  decide +kernel
theorem c3852t_closed : every (GhostNGram.checkLocal c3852M c3852S 1) c3852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3852tl c3852tr (by decide +kernel) c3852tl_closed c3852tr_closed
noncomputable def c3852 : VerifiedNonhalting4 := ⟨c3852M,
  GhostNGram.check_neverHalts c3852M c3852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3852t_closed)⟩
noncomputable def c3853M : Machine 4 := unpackMachine4 22956877217
noncomputable def c3853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8f3e33f8fcd00c00f13334c3e
noncomputable def c3853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ffccfcf3ffcc33f
noncomputable def c3853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3853tl c3853tr
noncomputable def c3853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3853t⟩
theorem c3853tl_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tl.values = true := by
  decide +kernel
theorem c3853tr_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853tr.values = true := by
  decide +kernel
theorem c3853t_closed : every (GhostNGram.checkLocal c3853M c3853S 1) c3853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3853tl c3853tr (by decide +kernel) c3853tl_closed c3853tr_closed
noncomputable def c3853 : VerifiedNonhalting4 := ⟨c3853M,
  GhostNGram.check_neverHalts c3853M c3853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3853t_closed)⟩
noncomputable def c3854M : Machine 4 := unpackMachine4 22957909217
noncomputable def c3854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff83c230f8f3e33f43fd00c033003c4ffd
noncomputable def c3854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c3854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3854tl c3854tr
noncomputable def c3854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3854t⟩
theorem c3854tl_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tl.values = true := by
  decide +kernel
theorem c3854tr_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854tr.values = true := by
  decide +kernel
theorem c3854t_closed : every (GhostNGram.checkLocal c3854M c3854S 1) c3854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3854tl c3854tr (by decide +kernel) c3854tl_closed c3854tr_closed
noncomputable def c3854 : VerifiedNonhalting4 := ⟨c3854M,
  GhostNGram.check_neverHalts c3854M c3854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3854t_closed)⟩
noncomputable def c3855M : Machine 4 := unpackMachine4 22959509217
noncomputable def c3855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd0fc83f100c03f003c4cfd
noncomputable def c3855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3855tl c3855tr
noncomputable def c3855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3855t⟩
theorem c3855tl_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tl.values = true := by
  decide +kernel
theorem c3855tr_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855tr.values = true := by
  decide +kernel
theorem c3855t_closed : every (GhostNGram.checkLocal c3855M c3855S 1) c3855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3855tl c3855tr (by decide +kernel) c3855tl_closed c3855tr_closed
noncomputable def c3855 : VerifiedNonhalting4 := ⟨c3855M,
  GhostNGram.check_neverHalts c3855M c3855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3855t_closed)⟩
noncomputable def c3856M : Machine 4 := unpackMachine4 22956957217
noncomputable def c3856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ffbc33f3fcffd30f83f100c00f133f4cfe
noncomputable def c3856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3856t⟩
theorem c3856t_closed : every (GhostNGram.checkLocal c3856M c3856S 1) c3856t.values = true := by
  decide +kernel
noncomputable def c3856 : VerifiedNonhalting4 := ⟨c3856M,
  GhostNGram.check_neverHalts c3856M c3856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3856t_closed)⟩
noncomputable def c3857M : Machine 4 := unpackMachine4 25516965337
noncomputable def c3857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe0f300f100c033003303c2
noncomputable def c3857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3857tl c3857tr
noncomputable def c3857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3857t⟩
theorem c3857tl_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tl.values = true := by
  decide +kernel
theorem c3857tr_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857tr.values = true := by
  decide +kernel
theorem c3857t_closed : every (GhostNGram.checkLocal c3857M c3857S 1) c3857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3857tl c3857tr (by decide +kernel) c3857tl_closed c3857tr_closed
noncomputable def c3857 : VerifiedNonhalting4 := ⟨c3857M,
  GhostNGram.check_neverHalts c3857M c3857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3857t_closed)⟩
noncomputable def c3858M : Machine 4 := unpackMachine4 25516965537
noncomputable def c3858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc43c230f83fc00c03f003f00f1
noncomputable def c3858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3858tl c3858tr
noncomputable def c3858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3858t⟩
theorem c3858tl_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tl.values = true := by
  decide +kernel
theorem c3858tr_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858tr.values = true := by
  decide +kernel
theorem c3858t_closed : every (GhostNGram.checkLocal c3858M c3858S 1) c3858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3858tl c3858tr (by decide +kernel) c3858tl_closed c3858tr_closed
noncomputable def c3858 : VerifiedNonhalting4 := ⟨c3858M,
  GhostNGram.check_neverHalts c3858M c3858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3858t_closed)⟩
noncomputable def c3859M : Machine 4 := unpackMachine4 25517173217
noncomputable def c3859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe03343cd00c033003c43c2
noncomputable def c3859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3859tl c3859tr
noncomputable def c3859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3859t⟩
theorem c3859tl_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tl.values = true := by
  decide +kernel
theorem c3859tr_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859tr.values = true := by
  decide +kernel
theorem c3859t_closed : every (GhostNGram.checkLocal c3859M c3859S 1) c3859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3859tl c3859tr (by decide +kernel) c3859tl_closed c3859tr_closed
noncomputable def c3859 : VerifiedNonhalting4 := ⟨c3859M,
  GhostNGram.check_neverHalts c3859M c3859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3859t_closed)⟩
noncomputable def c3860M : Machine 4 := unpackMachine4 25517253217
noncomputable def c3860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0ff43c230f83f100c03f003c40fd
noncomputable def c3860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3860tl c3860tr
noncomputable def c3860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3860t⟩
theorem c3860tl_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tl.values = true := by
  decide +kernel
theorem c3860tr_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860tr.values = true := by
  decide +kernel
theorem c3860t_closed : every (GhostNGram.checkLocal c3860M c3860S 1) c3860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3860tl c3860tr (by decide +kernel) c3860tl_closed c3860tr_closed
noncomputable def c3860 : VerifiedNonhalting4 := ⟨c3860M,
  GhostNGram.check_neverHalts c3860M c3860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3860t_closed)⟩
noncomputable def c3861M : Machine 4 := unpackMachine4 25517765217
noncomputable def c3861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccfe3ffbc330f08c3e00c033003c4f3e
noncomputable def c3861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0fcfff3f0fccff
noncomputable def c3861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3861tl c3861tr
noncomputable def c3861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3861t⟩
theorem c3861tl_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tl.values = true := by
  decide +kernel
theorem c3861tr_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861tr.values = true := by
  decide +kernel
theorem c3861t_closed : every (GhostNGram.checkLocal c3861M c3861S 1) c3861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3861tl c3861tr (by decide +kernel) c3861tl_closed c3861tr_closed
noncomputable def c3861 : VerifiedNonhalting4 := ⟨c3861M,
  GhostNGram.check_neverHalts c3861M c3861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3861t_closed)⟩
noncomputable def c3862M : Machine 4 := unpackMachine4 25517973217
noncomputable def c3862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff8fc230f8f3e0c34cc200c033103c43c2
noncomputable def c3862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c3862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3862tl c3862tr
noncomputable def c3862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3862t⟩
theorem c3862tl_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tl.values = true := by
  decide +kernel
theorem c3862tr_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862tr.values = true := by
  decide +kernel
theorem c3862t_closed : every (GhostNGram.checkLocal c3862M c3862S 1) c3862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3862tl c3862tr (by decide +kernel) c3862tl_closed c3862tr_closed
noncomputable def c3862 : VerifiedNonhalting4 := ⟨c3862M,
  GhostNGram.check_neverHalts c3862M c3862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3862t_closed)⟩
noncomputable def c3863M : Machine 4 := unpackMachine4 25518053217
noncomputable def c3863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0f08fc230f83f10cf433100c00f003c4cc2
noncomputable def c3863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3f0cff330fcff3f
noncomputable def c3863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3863tl c3863tr
noncomputable def c3863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3863t⟩
theorem c3863tl_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tl.values = true := by
  decide +kernel
theorem c3863tr_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863tr.values = true := by
  decide +kernel
theorem c3863t_closed : every (GhostNGram.checkLocal c3863M c3863S 1) c3863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3863tl c3863tr (by decide +kernel) c3863tl_closed c3863tr_closed
noncomputable def c3863 : VerifiedNonhalting4 := ⟨c3863M,
  GhostNGram.check_neverHalts c3863M c3863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3863t_closed)⟩
noncomputable def c3864M : Machine 4 := unpackMachine4 25518565277
noncomputable def c3864tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203c70f10fc8fcc00c0cccf333fcc
noncomputable def c3864tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f80feffcb03e30fb0fe
noncomputable def c3864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3864tll c3864tlr
noncomputable def c3864trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcfccff3ffcfc333ffbffe30cc3f3
noncomputable def c3864trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c3864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c3864trl c3864trr
noncomputable def c3864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c3864tl c3864tr
noncomputable def c3864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3864t⟩
theorem c3864tll_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tll.values = true := by
  decide +kernel
theorem c3864tlr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tlr.values = true := by
  decide +kernel
theorem c3864tl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3864tll c3864tlr (by decide +kernel) c3864tll_closed c3864tlr_closed
theorem c3864trl_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864trl.values = true := by
  decide +kernel
theorem c3864trr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864trr.values = true := by
  decide +kernel
theorem c3864tr_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c3864trl c3864trr (by decide +kernel) c3864trl_closed c3864trr_closed
theorem c3864t_closed : every (GhostNGram.checkLocal c3864M c3864S 1) c3864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c3864tl c3864tr (by decide +kernel) c3864tl_closed c3864tr_closed
noncomputable def c3864 : VerifiedNonhalting4 := ⟨c3864M,
  GhostNGram.check_neverHalts c3864M c3864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3864t_closed)⟩
noncomputable def c3865M : Machine 4 := unpackMachine4 25518565337
noncomputable def c3865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3e3cf8cfe3f300f100c030c33303f2
noncomputable def c3865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c3865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3865tl c3865tr
noncomputable def c3865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3865t⟩
theorem c3865tl_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tl.values = true := by
  decide +kernel
theorem c3865tr_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865tr.values = true := by
  decide +kernel
theorem c3865t_closed : every (GhostNGram.checkLocal c3865M c3865S 1) c3865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3865tl c3865tr (by decide +kernel) c3865tl_closed c3865tr_closed
noncomputable def c3865 : VerifiedNonhalting4 := ⟨c3865M,
  GhostNGram.check_neverHalts c3865M c3865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3865t_closed)⟩
noncomputable def c3866M : Machine 4 := unpackMachine4 25518565477
noncomputable def c3866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3e33f80f100c0cfc3ff03f2
noncomputable def c3866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3866tl c3866tr
noncomputable def c3866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3866t⟩
theorem c3866tl_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tl.values = true := by
  decide +kernel
theorem c3866tr_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866tr.values = true := by
  decide +kernel
theorem c3866t_closed : every (GhostNGram.checkLocal c3866M c3866S 1) c3866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3866tl c3866tr (by decide +kernel) c3866tl_closed c3866tr_closed
noncomputable def c3866 : VerifiedNonhalting4 := ⟨c3866M,
  GhostNGram.check_neverHalts c3866M c3866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3866t_closed)⟩
noncomputable def c3867M : Machine 4 := unpackMachine4 25518565537
noncomputable def c3867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3867tl c3867tr
noncomputable def c3867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3867t⟩
theorem c3867tl_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tl.values = true := by
  decide +kernel
theorem c3867tr_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867tr.values = true := by
  decide +kernel
theorem c3867t_closed : every (GhostNGram.checkLocal c3867M c3867S 1) c3867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3867tl c3867tr (by decide +kernel) c3867tl_closed c3867tr_closed
noncomputable def c3867 : VerifiedNonhalting4 := ⟨c3867M,
  GhostNGram.check_neverHalts c3867M c3867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3867t_closed)⟩
noncomputable def c3868M : Machine 4 := unpackMachine4 25519365217
noncomputable def c3868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe30f8cfe0fc40300fc00f10fcbc33
noncomputable def c3868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3868t⟩
theorem c3868t_closed : every (GhostNGram.checkLocal c3868M c3868S 1) c3868t.values = true := by
  decide +kernel
noncomputable def c3868 : VerifiedNonhalting4 := ⟨c3868M,
  GhostNGram.check_neverHalts c3868M c3868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3868t_closed)⟩
noncomputable def c3869M : Machine 4 := unpackMachine4 25519525217
noncomputable def c3869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff8c3e33f83f100c00f10fcbc33
noncomputable def c3869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3869t⟩
theorem c3869t_closed : every (GhostNGram.checkLocal c3869M c3869S 1) c3869t.values = true := by
  decide +kernel
noncomputable def c3869 : VerifiedNonhalting4 := ⟨c3869M,
  GhostNGram.check_neverHalts c3869M c3869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3869t_closed)⟩
noncomputable def c3870M : Machine 4 := unpackMachine4 2541765277
noncomputable def c3870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3e0008c3ef0cf0f133c700c00c303003c7cf1
noncomputable def c3870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3870t⟩
theorem c3870t_closed : every (GhostNGram.checkLocal c3870M c3870S 1) c3870t.values = true := by
  decide +kernel
noncomputable def c3870 : VerifiedNonhalting4 := ⟨c3870M,
  GhostNGram.check_neverHalts c3870M c3870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3870t_closed)⟩
noncomputable def c3871M : Machine 4 := unpackMachine4 2543365277
noncomputable def c3871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1c3c300c00c303003c00f1
noncomputable def c3871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccff0f8cfeffc403230fbcfe
noncomputable def c3871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3871tl c3871tr
noncomputable def c3871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3871t⟩
theorem c3871tl_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tl.values = true := by
  decide +kernel
theorem c3871tr_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871tr.values = true := by
  decide +kernel
theorem c3871t_closed : every (GhostNGram.checkLocal c3871M c3871S 1) c3871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3871tl c3871tr (by decide +kernel) c3871tl_closed c3871tr_closed
noncomputable def c3871 : VerifiedNonhalting4 := ⟨c3871M,
  GhostNGram.check_neverHalts c3871M c3871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3871t_closed)⟩
noncomputable def c3872M : Machine 4 := unpackMachine4 2541765377
noncomputable def c3872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3008c3ef0cc0f100c000cc030002
noncomputable def c3872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3872t⟩
theorem c3872t_closed : every (GhostNGram.checkLocal c3872M c3872S 1) c3872t.values = true := by
  decide +kernel
noncomputable def c3872 : VerifiedNonhalting4 := ⟨c3872M,
  GhostNGram.check_neverHalts c3872M c3872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3872t_closed)⟩
noncomputable def c3873M : Machine 4 := unpackMachine4 2543365377
noncomputable def c3873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333330c03330cc03c30f000c3030ccc300c
noncomputable def c3873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332ffc4c32f0c83f103c4cf1f3c4ff1
noncomputable def c3873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3873tll c3873tlr
noncomputable def c3873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fcf8cfef3f833efcc8c3ef0f8f3e
noncomputable def c3873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f33cfcf3f03cccf
noncomputable def c3873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3873trl c3873trr
noncomputable def c3873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3873tl c3873tr
noncomputable def c3873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3873t⟩
theorem c3873tll_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tll.values = true := by
  decide +kernel
theorem c3873tlr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tlr.values = true := by
  decide +kernel
theorem c3873tl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3873tll c3873tlr (by decide +kernel) c3873tll_closed c3873tlr_closed
theorem c3873trl_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873trl.values = true := by
  decide +kernel
theorem c3873trr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873trr.values = true := by
  decide +kernel
theorem c3873tr_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3873trl c3873trr (by decide +kernel) c3873trl_closed c3873trr_closed
theorem c3873t_closed : every (GhostNGram.checkLocal c3873M c3873S 1) c3873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3873tl c3873tr (by decide +kernel) c3873tl_closed c3873tr_closed
noncomputable def c3873 : VerifiedNonhalting4 := ⟨c3873M,
  GhostNGram.check_neverHalts c3873M c3873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3873t_closed)⟩
noncomputable def c3874M : Machine 4 := unpackMachine4 2541765577
noncomputable def c3874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3f33fc03c433c00c0330c0f333c
noncomputable def c3874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333f08c3e3cfbf33
noncomputable def c3874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3874tl c3874tr
noncomputable def c3874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3874t⟩
theorem c3874tl_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tl.values = true := by
  decide +kernel
theorem c3874tr_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874tr.values = true := by
  decide +kernel
theorem c3874t_closed : every (GhostNGram.checkLocal c3874M c3874S 1) c3874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3874tl c3874tr (by decide +kernel) c3874tl_closed c3874tr_closed
noncomputable def c3874 : VerifiedNonhalting4 := ⟨c3874M,
  GhostNGram.check_neverHalts c3874M c3874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3874t_closed)⟩
noncomputable def c3875M : Machine 4 := unpackMachine4 2543365577
noncomputable def c3875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf20fc4cf233c7ffc03c7cf1cff30fc0ff03f000c3030c0f0ffc
noncomputable def c3875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ff8cfe0ff8c3e3fcbff2f0fbffe
noncomputable def c3875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3875tl c3875tr
noncomputable def c3875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3875t⟩
theorem c3875tl_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tl.values = true := by
  decide +kernel
theorem c3875tr_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875tr.values = true := by
  decide +kernel
theorem c3875t_closed : every (GhostNGram.checkLocal c3875M c3875S 1) c3875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3875tl c3875tr (by decide +kernel) c3875tl_closed c3875tr_closed
noncomputable def c3875 : VerifiedNonhalting4 := ⟨c3875M,
  GhostNGram.check_neverHalts c3875M c3875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3875t_closed)⟩
noncomputable def c3876M : Machine 4 := unpackMachine4 3820837217
noncomputable def c3876tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ce73830001539ce0c05480003832ba00000e0e12800003835424000207400500ed855000000006000000003281015c0002074002800048e
noncomputable def c3876tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a003b6b2c05700076c35424001db0c0051db56c30000dab6aac0a80007937000156d4e0c0001db5517000a001dc9c00280edabb
noncomputable def c3876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57308035) c3876tl c3876tr
noncomputable def c3876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b53b6adab4076b6a7a9ce739c0038000), (unpackWindows 6 3 5 0x15090150015c00280028000), c3876t⟩
theorem c3876tl_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876tl.values = true := by
  decide +kernel
theorem c3876tr_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876tr.values = true := by
  decide +kernel
theorem c3876t_closed : every (GhostNGram.checkLocal c3876M c3876S 2) c3876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57308035) c3876tl c3876tr (by decide +kernel) c3876tl_closed c3876tr_closed
noncomputable def c3876 : VerifiedNonhalting4 := ⟨c3876M,
  GhostNGram.check_neverHalts c3876M c3876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3876t_closed)⟩
noncomputable def c3877M : Machine 4 := unpackMachine4 3820853217
noncomputable def c3877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fcf3333fc3330f8f3efccc0cdc03730d3cc003030c033003c70cd
noncomputable def c3877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3877t⟩
theorem c3877t_closed : every (GhostNGram.checkLocal c3877M c3877S 1) c3877t.values = true := by
  decide +kernel
noncomputable def c3877 : VerifiedNonhalting4 := ⟨c3877M,
  GhostNGram.check_neverHalts c3877M c3877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3877t_closed)⟩
noncomputable def c3878M : Machine 4 := unpackMachine4 3822621217
noncomputable def c3878tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c340c0d003c4c00d330343031030c7fff0fcfc0fff0000c43c31
noncomputable def c3878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3878tll c3878tlr
noncomputable def c3878trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30323c0c83fcd0cf34f3cd3ff34f0cd0f3343f0d03c34cf0d0c334fccd
noncomputable def c3878trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33cf3333c0ccfc333fcccff320c0f8f3323f0c833320fcc83c3e
noncomputable def c3878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c3878trl c3878trr
noncomputable def c3878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c3878tl c3878tr
noncomputable def c3878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3878t⟩
theorem c3878tll_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tll.values = true := by
  decide +kernel
theorem c3878tlr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tlr.values = true := by
  decide +kernel
theorem c3878tl_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3878tll c3878tlr (by decide +kernel) c3878tll_closed c3878tlr_closed
theorem c3878trl_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878trl.values = true := by
  decide +kernel
theorem c3878trr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878trr.values = true := by
  decide +kernel
theorem c3878tr_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c3878trl c3878trr (by decide +kernel) c3878trl_closed c3878trr_closed
theorem c3878t_closed : every (GhostNGram.checkLocal c3878M c3878S 2) c3878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c3878tl c3878tr (by decide +kernel) c3878tl_closed c3878tr_closed
noncomputable def c3878 : VerifiedNonhalting4 := ⟨c3878M,
  GhostNGram.check_neverHalts c3878M c3878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3878t_closed)⟩
noncomputable def c3879M : Machine 4 := unpackMachine4 3820893297
noncomputable def c3879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cff0ccc3ec0cccf303f70f1c0f4c0c00c0c3003c70fd
noncomputable def c3879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3879t⟩
theorem c3879t_closed : every (GhostNGram.checkLocal c3879M c3879S 1) c3879t.values = true := by
  decide +kernel
noncomputable def c3879 : VerifiedNonhalting4 := ⟨c3879M,
  GhostNGram.check_neverHalts c3879M c3879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3879t_closed)⟩
noncomputable def c3880M : Machine 4 := unpackMachine4 3820893537
noncomputable def c3880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f0fff0cc0f0c0fc3cfc00ff0000c330300cfc03ff0
noncomputable def c3880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc03ff0cffcf3ff333fc30ff3c3fc0cff0f3fc
noncomputable def c3880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c3880tll c3880tlr
noncomputable def c3880trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f7c0fdf0ff4c03d3fff000f103fc7c03d
noncomputable def c3880trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0c33cf0cf3cf3c3ffe0fff4303e0cff8f033
noncomputable def c3880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c3880trl c3880trr
noncomputable def c3880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3880tl c3880tr
noncomputable def c3880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xf0fc300), c3880t⟩
theorem c3880tll_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tll.values = true := by
  decide +kernel
theorem c3880tlr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tlr.values = true := by
  decide +kernel
theorem c3880tl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c3880tll c3880tlr (by decide +kernel) c3880tll_closed c3880tlr_closed
theorem c3880trl_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trl.values = true := by
  decide +kernel
theorem c3880trr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880trr.values = true := by
  decide +kernel
theorem c3880tr_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c3880trl c3880trr (by decide +kernel) c3880trl_closed c3880trr_closed
theorem c3880t_closed : every (GhostNGram.checkLocal c3880M c3880S 2) c3880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3880tl c3880tr (by decide +kernel) c3880tl_closed c3880tr_closed
noncomputable def c3880 : VerifiedNonhalting4 := ⟨c3880M,
  GhostNGram.check_neverHalts c3880M c3880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3880t_closed)⟩
noncomputable def c3881M : Machine 4 := unpackMachine4 3820933237
noncomputable def c3881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f7c03d003c403cc03f300ff1000300ff03ffc0f0f0000c030f03cfc000cc
noncomputable def c3881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c30cf0fff8f0333c33c3ffd0c0f833fd00ff7c3fdf3ff433fe
noncomputable def c3881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3881tl c3881tr
noncomputable def c3881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3881t⟩
theorem c3881tl_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tl.values = true := by
  decide +kernel
theorem c3881tr_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881tr.values = true := by
  decide +kernel
theorem c3881t_closed : every (GhostNGram.checkLocal c3881M c3881S 2) c3881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3881tl c3881tr (by decide +kernel) c3881tl_closed c3881tr_closed
noncomputable def c3881 : VerifiedNonhalting4 := ⟨c3881M,
  GhostNGram.check_neverHalts c3881M c3881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3881t_closed)⟩
noncomputable def c3882M : Machine 4 := unpackMachine4 3820933257
noncomputable def c3882tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff4c03d003c40ff1f00f40ff03ffc0f0f0000c030f03cfc00fcc
noncomputable def c3882tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffd0cff40ffd0fff43ffe
noncomputable def c3882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3882tl c3882tr
noncomputable def c3882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3882t⟩
theorem c3882tl_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tl.values = true := by
  decide +kernel
theorem c3882tr_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882tr.values = true := by
  decide +kernel
theorem c3882t_closed : every (GhostNGram.checkLocal c3882M c3882S 2) c3882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3882tl c3882tr (by decide +kernel) c3882tl_closed c3882tr_closed
noncomputable def c3882 : VerifiedNonhalting4 := ⟨c3882M,
  GhostNGram.check_neverHalts c3882M c3882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3882t_closed)⟩
noncomputable def c3883M : Machine 4 := unpackMachine4 3820933277
noncomputable def c3883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c030f03c3c0f3f0
noncomputable def c3883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff7c03d003c40ff1300f4c0fd
noncomputable def c3883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c3883tll c3883tlr
noncomputable def c3883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e00ffbcffd0cff40ffd33ff43ffd
noncomputable def c3883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cf0cf0fff8f0330c33c33cf
noncomputable def c3883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3883trl c3883trr
noncomputable def c3883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3883tl c3883tr
noncomputable def c3883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3883t⟩
theorem c3883tll_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tll.values = true := by
  decide +kernel
theorem c3883tlr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tlr.values = true := by
  decide +kernel
theorem c3883tl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c3883tll c3883tlr (by decide +kernel) c3883tll_closed c3883tlr_closed
theorem c3883trl_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trl.values = true := by
  decide +kernel
theorem c3883trr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883trr.values = true := by
  decide +kernel
theorem c3883tr_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3883trl c3883trr (by decide +kernel) c3883trl_closed c3883trr_closed
theorem c3883t_closed : every (GhostNGram.checkLocal c3883M c3883S 2) c3883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3883tl c3883tr (by decide +kernel) c3883tl_closed c3883tr_closed
noncomputable def c3883 : VerifiedNonhalting4 := ⟨c3883M,
  GhostNGram.check_neverHalts c3883M c3883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3883t_closed)⟩
noncomputable def c3884M : Machine 4 := unpackMachine4 3820933297
noncomputable def c3884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd003f7c0fd300f400f103fc7c03d3ffc0f3f003fc0f0f0000c030f000fc00fcc
noncomputable def c3884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf00f3c30cf3c33cf3cf0fff8303e0cffbcffd0cff40ffd0fff4f033
noncomputable def c3884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3884tl c3884tr
noncomputable def c3884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3884t⟩
theorem c3884tl_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tl.values = true := by
  decide +kernel
theorem c3884tr_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884tr.values = true := by
  decide +kernel
theorem c3884t_closed : every (GhostNGram.checkLocal c3884M c3884S 2) c3884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3884tl c3884tr (by decide +kernel) c3884tl_closed c3884tr_closed
noncomputable def c3884 : VerifiedNonhalting4 := ⟨c3884M,
  GhostNGram.check_neverHalts c3884M c3884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3884t_closed)⟩
noncomputable def c3885M : Machine 4 := unpackMachine4 3820933337
noncomputable def c3885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc0f0f0000c00f300c3c0f3f0
noncomputable def c3885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff4c03d003c40cf103fc7c03d
noncomputable def c3885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c3885tll c3885tlr
noncomputable def c3885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff8303e0fcfbcffd0cff40ffd33ff43ffd
noncomputable def c3885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3c30cf3c0ccf3f33ffccf0cf
noncomputable def c3885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c3885trl c3885trr
noncomputable def c3885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3885tl c3885tr
noncomputable def c3885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c3885t⟩
theorem c3885tll_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tll.values = true := by
  decide +kernel
theorem c3885tlr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tlr.values = true := by
  decide +kernel
theorem c3885tl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c3885tll c3885tlr (by decide +kernel) c3885tll_closed c3885tlr_closed
theorem c3885trl_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trl.values = true := by
  decide +kernel
theorem c3885trr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885trr.values = true := by
  decide +kernel
theorem c3885tr_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c3885trl c3885trr (by decide +kernel) c3885trl_closed c3885trr_closed
theorem c3885t_closed : every (GhostNGram.checkLocal c3885M c3885S 2) c3885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3885tl c3885tr (by decide +kernel) c3885tl_closed c3885tr_closed
noncomputable def c3885 : VerifiedNonhalting4 := ⟨c3885M,
  GhostNGram.check_neverHalts c3885M c3885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3885t_closed)⟩
noncomputable def c3886M : Machine 4 := unpackMachine4 3820933397
noncomputable def c3886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff7c0fdf33f7c03d03fc4c03df3cf40fcc03fc0fff03f3c000300c3c0f0f03cfc000f1
noncomputable def c3886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c30cf00fcc0ff33c33c0f330fff8f0330c0f833fdf3ff43ffd0cff80cf3
noncomputable def c3886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3886tl c3886tr
noncomputable def c3886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3886t⟩
theorem c3886tl_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tl.values = true := by
  decide +kernel
theorem c3886tr_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886tr.values = true := by
  decide +kernel
theorem c3886t_closed : every (GhostNGram.checkLocal c3886M c3886S 2) c3886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3886tl c3886tr (by decide +kernel) c3886tl_closed c3886tr_closed
noncomputable def c3886 : VerifiedNonhalting4 := ⟨c3886M,
  GhostNGram.check_neverHalts c3886M c3886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3886t_closed)⟩
noncomputable def c3887M : Machine 4 := unpackMachine4 3820933437
noncomputable def c3887tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff0fc0f3f3f003fc0fff03c3c3f0f0000c3f0300c3c0f3f0
noncomputable def c3887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc4fffcffff000f1fcff00ffcfc3f033fc3cff03ffc
noncomputable def c3887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c3887tll c3887tlr
noncomputable def c3887trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff433fd3cff7f3fdfc3f403fdf00f7c0fd3c3f7c3fd
noncomputable def c3887trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c30cf3c33cf3cf0cff83ffe3fff7fffd0c0f8f033
noncomputable def c3887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c3887trl c3887trr
noncomputable def c3887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c3887tl c3887tr
noncomputable def c3887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3887t⟩
theorem c3887tll_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tll.values = true := by
  decide +kernel
theorem c3887tlr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tlr.values = true := by
  decide +kernel
theorem c3887tl_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c3887tll c3887tlr (by decide +kernel) c3887tll_closed c3887tlr_closed
theorem c3887trl_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887trl.values = true := by
  decide +kernel
theorem c3887trr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887trr.values = true := by
  decide +kernel
theorem c3887tr_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c3887trl c3887trr (by decide +kernel) c3887trl_closed c3887trr_closed
theorem c3887t_closed : every (GhostNGram.checkLocal c3887M c3887S 2) c3887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c3887tl c3887tr (by decide +kernel) c3887tl_closed c3887tr_closed
noncomputable def c3887 : VerifiedNonhalting4 := ⟨c3887M,
  GhostNGram.check_neverHalts c3887M c3887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3887t_closed)⟩
noncomputable def c3888M : Machine 4 := unpackMachine4 3820933457
noncomputable def c3888tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3888tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3888tl c3888tr
noncomputable def c3888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3888t⟩
theorem c3888tl_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tl.values = true := by
  decide +kernel
theorem c3888tr_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888tr.values = true := by
  decide +kernel
theorem c3888t_closed : every (GhostNGram.checkLocal c3888M c3888S 2) c3888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3888tl c3888tr (by decide +kernel) c3888tl_closed c3888tr_closed
noncomputable def c3888 : VerifiedNonhalting4 := ⟨c3888M,
  GhostNGram.check_neverHalts c3888M c3888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3888t_closed)⟩
noncomputable def c3889M : Machine 4 := unpackMachine4 3820933477
noncomputable def c3889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3889tl c3889tr
noncomputable def c3889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3889t⟩
theorem c3889tl_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tl.values = true := by
  decide +kernel
theorem c3889tr_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889tr.values = true := by
  decide +kernel
theorem c3889t_closed : every (GhostNGram.checkLocal c3889M c3889S 2) c3889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3889tl c3889tr (by decide +kernel) c3889tl_closed c3889tr_closed
noncomputable def c3889 : VerifiedNonhalting4 := ⟨c3889M,
  GhostNGram.check_neverHalts c3889M c3889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3889t_closed)⟩
noncomputable def c3890M : Machine 4 := unpackMachine4 3820933497
noncomputable def c3890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4c0fdf03f4c03d003c40ff1f00f4fff003fc03ff00cfc000300c3c0f0f03cfc00ffc
noncomputable def c3890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf0ff3cf0cf3c0cc30cf0cf3c33fe0fff4303e33ff7c3fd0cff40ffdf3ff43ffe
noncomputable def c3890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3890tl c3890tr
noncomputable def c3890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3890t⟩
theorem c3890tl_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tl.values = true := by
  decide +kernel
theorem c3890tr_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890tr.values = true := by
  decide +kernel
theorem c3890t_closed : every (GhostNGram.checkLocal c3890M c3890S 2) c3890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3890tl c3890tr (by decide +kernel) c3890tl_closed c3890tr_closed
noncomputable def c3890 : VerifiedNonhalting4 := ⟨c3890M,
  GhostNGram.check_neverHalts c3890M c3890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3890t_closed)⟩
noncomputable def c3891M : Machine 4 := unpackMachine4 3820933537
noncomputable def c3891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3891tl c3891tr
noncomputable def c3891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3891t⟩
theorem c3891tl_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tl.values = true := by
  decide +kernel
theorem c3891tr_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891tr.values = true := by
  decide +kernel
theorem c3891t_closed : every (GhostNGram.checkLocal c3891M c3891S 2) c3891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3891tl c3891tr (by decide +kernel) c3891tl_closed c3891tr_closed
noncomputable def c3891 : VerifiedNonhalting4 := ⟨c3891M,
  GhostNGram.check_neverHalts c3891M c3891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3891t_closed)⟩
noncomputable def c3892M : Machine 4 := unpackMachine4 3820933557
noncomputable def c3892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd003c40ff1300f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c0cc30cf3c33c303e0cffbcffdf0ff433fd0fff43ffe
noncomputable def c3892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3892tl c3892tr
noncomputable def c3892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3892t⟩
theorem c3892tl_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tl.values = true := by
  decide +kernel
theorem c3892tr_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892tr.values = true := by
  decide +kernel
theorem c3892t_closed : every (GhostNGram.checkLocal c3892M c3892S 2) c3892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3892tl c3892tr (by decide +kernel) c3892tl_closed c3892tr_closed
noncomputable def c3892 : VerifiedNonhalting4 := ⟨c3892M,
  GhostNGram.check_neverHalts c3892M c3892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3892t_closed)⟩
noncomputable def c3893M : Machine 4 := unpackMachine4 3820933597
noncomputable def c3893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd00ff4c03d003c40ff1f00f40ff03ffc0f0f0000c030f03cfc00ffc
noncomputable def c3893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf03fcc30cf3c33c33fe0fff83ffd0cff7cffd0c0f8f033
noncomputable def c3893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3893tl c3893tr
noncomputable def c3893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3893t⟩
theorem c3893tl_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tl.values = true := by
  decide +kernel
theorem c3893tr_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893tr.values = true := by
  decide +kernel
theorem c3893t_closed : every (GhostNGram.checkLocal c3893M c3893S 2) c3893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3893tl c3893tr (by decide +kernel) c3893tl_closed c3893tr_closed
noncomputable def c3893 : VerifiedNonhalting4 := ⟨c3893M,
  GhostNGram.check_neverHalts c3893M c3893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3893t_closed)⟩
noncomputable def c3894M : Machine 4 := unpackMachine4 8940805237
noncomputable def c3894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c430c3c33f0cc3c0c0c00c303003c3c0c
noncomputable def c3894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e0fc4ff1ffc4cfe
noncomputable def c3894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3894tl c3894tr
noncomputable def c3894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3894t⟩
theorem c3894tl_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tl.values = true := by
  decide +kernel
theorem c3894tr_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894tr.values = true := by
  decide +kernel
theorem c3894t_closed : every (GhostNGram.checkLocal c3894M c3894S 1) c3894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3894tl c3894tr (by decide +kernel) c3894tl_closed c3894tr_closed
noncomputable def c3894 : VerifiedNonhalting4 := ⟨c3894M,
  GhostNGram.check_neverHalts c3894M c3894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3894t_closed)⟩
noncomputable def c3895M : Machine 4 := unpackMachine4 8940805257
noncomputable def c3895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0ccccf03c40300c30c3e
noncomputable def c3895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3895t⟩
theorem c3895t_closed : every (GhostNGram.checkLocal c3895M c3895S 1) c3895t.values = true := by
  decide +kernel
noncomputable def c3895 : VerifiedNonhalting4 := ⟨c3895M,
  GhostNGram.check_neverHalts c3895M c3895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3895t_closed)⟩
noncomputable def c3896M : Machine 4 := unpackMachine4 8940965277
noncomputable def c3896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0308c3ef0cc0f100c000c0c30002
noncomputable def c3896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3896t⟩
theorem c3896t_closed : every (GhostNGram.checkLocal c3896M c3896S 1) c3896t.values = true := by
  decide +kernel
noncomputable def c3896 : VerifiedNonhalting4 := ⟨c3896M,
  GhostNGram.check_neverHalts c3896M c3896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3896t_closed)⟩
noncomputable def c3897M : Machine 4 := unpackMachine4 8941285277
noncomputable def c3897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe30f83c200f833e0c080f1000800c00c03300c300c2
noncomputable def c3897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cc0f3c3cccf3fcccf3f3ccf3330cfc33fccfff3
noncomputable def c3897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3897tl c3897tr
noncomputable def c3897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3897t⟩
theorem c3897tl_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tl.values = true := by
  decide +kernel
theorem c3897tr_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897tr.values = true := by
  decide +kernel
theorem c3897t_closed : every (GhostNGram.checkLocal c3897M c3897S 1) c3897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3897tl c3897tr (by decide +kernel) c3897tl_closed c3897tr_closed
noncomputable def c3897 : VerifiedNonhalting4 := ⟨c3897M,
  GhostNGram.check_neverHalts c3897M c3897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3897t_closed)⟩
noncomputable def c3898M : Machine 4 := unpackMachine4 8941445277
noncomputable def c3898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33003c0c200c030c03c4c3e
noncomputable def c3898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3898t⟩
theorem c3898t_closed : every (GhostNGram.checkLocal c3898M c3898S 1) c3898t.values = true := by
  decide +kernel
noncomputable def c3898 : VerifiedNonhalting4 := ⟨c3898M,
  GhostNGram.check_neverHalts c3898M c3898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3898t_closed)⟩
noncomputable def c3899M : Machine 4 := unpackMachine4 8941765277
noncomputable def c3899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80c20f0830c00c033003c4f3e
noncomputable def c3899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3899t⟩
theorem c3899t_closed : every (GhostNGram.checkLocal c3899M c3899S 1) c3899t.values = true := by
  decide +kernel
noncomputable def c3899 : VerifiedNonhalting4 := ⟨c3899M,
  GhostNGram.check_neverHalts c3899M c3899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3899t_closed)⟩
noncomputable def c3900M : Machine 4 := unpackMachine4 8942085277
noncomputable def c3900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf30f0830203080f100c030c0008c3e
noncomputable def c3900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3900t⟩
theorem c3900t_closed : every (GhostNGram.checkLocal c3900M c3900S 1) c3900t.values = true := by
  decide +kernel
noncomputable def c3900 : VerifiedNonhalting4 := ⟨c3900M,
  GhostNGram.check_neverHalts c3900M c3900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3900t_closed)⟩
noncomputable def c3901M : Machine 4 := unpackMachine4 8942245277
noncomputable def c3901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333fcf3fccc0f30fcfc3330f8f3e03080300c300f10f08333
noncomputable def c3901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3901t⟩
theorem c3901t_closed : every (GhostNGram.checkLocal c3901M c3901S 1) c3901t.values = true := by
  decide +kernel
noncomputable def c3901 : VerifiedNonhalting4 := ⟨c3901M,
  GhostNGram.check_neverHalts c3901M c3901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3901t_closed)⟩
noncomputable def c3902M : Machine 4 := unpackMachine4 8942885277
noncomputable def c3902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30fbc3303c40300c300f2
noncomputable def c3902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3902t⟩
theorem c3902t_closed : every (GhostNGram.checkLocal c3902M c3902S 1) c3902t.values = true := by
  decide +kernel
noncomputable def c3902 : VerifiedNonhalting4 := ⟨c3902M,
  GhostNGram.check_neverHalts c3902M c3902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3902t_closed)⟩
noncomputable def c3903M : Machine 4 := unpackMachine4 8943045277
noncomputable def c3903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8c3303c83f230f80f100c800c00c03300c30332
noncomputable def c3903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333cff3ffcccf33ccff33f3ccc0f
noncomputable def c3903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3903tl c3903tr
noncomputable def c3903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3903t⟩
theorem c3903tl_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tl.values = true := by
  decide +kernel
theorem c3903tr_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903tr.values = true := by
  decide +kernel
theorem c3903t_closed : every (GhostNGram.checkLocal c3903M c3903S 1) c3903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3903tl c3903tr (by decide +kernel) c3903tl_closed c3903tr_closed
noncomputable def c3903 : VerifiedNonhalting4 := ⟨c3903M,
  GhostNGram.check_neverHalts c3903M c3903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3903t_closed)⟩
noncomputable def c3904M : Machine 4 := unpackMachine4 8943525277
noncomputable def c3904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf10c30f0c00c0c0cf033f0c
noncomputable def c3904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3ec0c80f2c3c8cfe
noncomputable def c3904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3904tl c3904tr
noncomputable def c3904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3904t⟩
theorem c3904tl_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tl.values = true := by
  decide +kernel
theorem c3904tr_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904tr.values = true := by
  decide +kernel
theorem c3904t_closed : every (GhostNGram.checkLocal c3904M c3904S 1) c3904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3904tl c3904tr (by decide +kernel) c3904tl_closed c3904tr_closed
noncomputable def c3904 : VerifiedNonhalting4 := ⟨c3904M,
  GhostNGram.check_neverHalts c3904M c3904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3904t_closed)⟩
noncomputable def c3905M : Machine 4 := unpackMachine4 8943685277
noncomputable def c3905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3ef0cc0f200c030c03c43f2
noncomputable def c3905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3905t⟩
theorem c3905t_closed : every (GhostNGram.checkLocal c3905M c3905S 1) c3905t.values = true := by
  decide +kernel
noncomputable def c3905 : VerifiedNonhalting4 := ⟨c3905M,
  GhostNGram.check_neverHalts c3905M c3905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3905t_closed)⟩
noncomputable def c3906M : Machine 4 := unpackMachine4 8943845277
noncomputable def c3906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30fbc330fcc0f200c030c03c43f2
noncomputable def c3906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3906t⟩
theorem c3906t_closed : every (GhostNGram.checkLocal c3906M c3906S 1) c3906t.values = true := by
  decide +kernel
noncomputable def c3906 : VerifiedNonhalting4 := ⟨c3906M,
  GhostNGram.check_neverHalts c3906M c3906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3906t_closed)⟩
noncomputable def c3907M : Machine 4 := unpackMachine4 8940805297
noncomputable def c3907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc3e00c030c03c7c33
noncomputable def c3907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3907t⟩
theorem c3907t_closed : every (GhostNGram.checkLocal c3907M c3907S 1) c3907t.values = true := by
  decide +kernel
noncomputable def c3907 : VerifiedNonhalting4 := ⟨c3907M,
  GhostNGram.check_neverHalts c3907M c3907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3907t_closed)⟩
noncomputable def c3908M : Machine 4 := unpackMachine4 8940805337
noncomputable def c3908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c030c03c7c33
noncomputable def c3908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3908t⟩
theorem c3908t_closed : every (GhostNGram.checkLocal c3908M c3908S 1) c3908t.values = true := by
  decide +kernel
noncomputable def c3908 : VerifiedNonhalting4 := ⟨c3908M,
  GhostNGram.check_neverHalts c3908M c3908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3908t_closed)⟩
noncomputable def c3909M : Machine 4 := unpackMachine4 8941125357
noncomputable def c3909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73c313f0c7fc31f0c300c31000c0030c30c303c31
noncomputable def c3909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfcc0f8f0330c33ff302f03c433023cc08303e
noncomputable def c3909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c3909tl c3909tr
noncomputable def c3909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c3909t⟩
theorem c3909tl_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tl.values = true := by
  decide +kernel
theorem c3909tr_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909tr.values = true := by
  decide +kernel
theorem c3909t_closed : every (GhostNGram.checkLocal c3909M c3909S 2) c3909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c3909tl c3909tr (by decide +kernel) c3909tl_closed c3909tr_closed
noncomputable def c3909 : VerifiedNonhalting4 := ⟨c3909M,
  GhostNGram.check_neverHalts c3909M c3909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3909t_closed)⟩
noncomputable def c3910M : Machine 4 := unpackMachine4 8941445357
noncomputable def c3910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0ccf0230f8f3e00c40f100c03300c30c02
noncomputable def c3910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cff3cf3f3fccf0f333ccff3
noncomputable def c3910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c3910tl c3910tr
noncomputable def c3910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3910t⟩
theorem c3910tl_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tl.values = true := by
  decide +kernel
theorem c3910tr_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910tr.values = true := by
  decide +kernel
theorem c3910t_closed : every (GhostNGram.checkLocal c3910M c3910S 1) c3910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c3910tl c3910tr (by decide +kernel) c3910tl_closed c3910tr_closed
noncomputable def c3910 : VerifiedNonhalting4 := ⟨c3910M,
  GhostNGram.check_neverHalts c3910M c3910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3910t_closed)⟩
noncomputable def c3911M : Machine 4 := unpackMachine4 8941765357
noncomputable def c3911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffcccf3ef0cfcf33c080f1300830c00c000c00c4c3e
noncomputable def c3911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3911t⟩
theorem c3911t_closed : every (GhostNGram.checkLocal c3911M c3911S 1) c3911t.values = true := by
  decide +kernel
noncomputable def c3911 : VerifiedNonhalting4 := ⟨c3911M,
  GhostNGram.check_neverHalts c3911M c3911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3911t_closed)⟩
noncomputable def c3912M : Machine 4 := unpackMachine4 8942085357
noncomputable def c3912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3008f0200f803100c03300c300f1
noncomputable def c3912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffcc0cf333ff3330cfc333ccfcf3
noncomputable def c3912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3912tl c3912tr
noncomputable def c3912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3912t⟩
theorem c3912tl_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tl.values = true := by
  decide +kernel
theorem c3912tr_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912tr.values = true := by
  decide +kernel
theorem c3912t_closed : every (GhostNGram.checkLocal c3912M c3912S 1) c3912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3912tl c3912tr (by decide +kernel) c3912tl_closed c3912tr_closed
noncomputable def c3912 : VerifiedNonhalting4 := ⟨c3912M,
  GhostNGram.check_neverHalts c3912M c3912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3912t_closed)⟩
noncomputable def c3913M : Machine 4 := unpackMachine4 8942245357
noncomputable def c3913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf003cccff3cfc33fccfff330f8c023c0803100c030c03c4f3e
noncomputable def c3913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3913t⟩
theorem c3913t_closed : every (GhostNGram.checkLocal c3913M c3913S 1) c3913t.values = true := by
  decide +kernel
noncomputable def c3913 : VerifiedNonhalting4 := ⟨c3913M,
  GhostNGram.check_neverHalts c3913M c3913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3913t_closed)⟩
noncomputable def c3914M : Machine 4 := unpackMachine4 8943045357
noncomputable def c3914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f8c323cc803100c030c03c4f3e
noncomputable def c3914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3914t⟩
theorem c3914t_closed : every (GhostNGram.checkLocal c3914M c3914S 1) c3914t.values = true := by
  decide +kernel
noncomputable def c3914 : VerifiedNonhalting4 := ⟨c3914M,
  GhostNGram.check_neverHalts c3914M c3914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3914t_closed)⟩
noncomputable def c3915M : Machine 4 := unpackMachine4 8943365357
noncomputable def c3915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc40f130c83cc00c030c0330031
noncomputable def c3915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333fc8c3e3cfbf33
noncomputable def c3915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3915tl c3915tr
noncomputable def c3915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3915t⟩
theorem c3915tl_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tl.values = true := by
  decide +kernel
theorem c3915tr_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915tr.values = true := by
  decide +kernel
theorem c3915t_closed : every (GhostNGram.checkLocal c3915M c3915S 1) c3915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3915tl c3915tr (by decide +kernel) c3915tl_closed c3915tr_closed
noncomputable def c3915 : VerifiedNonhalting4 := ⟨c3915M,
  GhostNGram.check_neverHalts c3915M c3915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3915t_closed)⟩
noncomputable def c3916M : Machine 4 := unpackMachine4 8943685357
noncomputable def c3916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30c8f3230f803100c000c0c300f1
noncomputable def c3916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c3916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3916tl c3916tr
noncomputable def c3916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3916t⟩
theorem c3916tl_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tl.values = true := by
  decide +kernel
theorem c3916tr_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916tr.values = true := by
  decide +kernel
theorem c3916t_closed : every (GhostNGram.checkLocal c3916M c3916S 1) c3916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3916tl c3916tr (by decide +kernel) c3916tl_closed c3916tr_closed
noncomputable def c3916 : VerifiedNonhalting4 := ⟨c3916M,
  GhostNGram.check_neverHalts c3916M c3916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3916t_closed)⟩
noncomputable def c3917M : Machine 4 := unpackMachine4 8943845357
noncomputable def c3917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf3f0cff33ffccc3e30c8f3200c40300cc030c03c4f3e
noncomputable def c3917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3917t⟩
theorem c3917t_closed : every (GhostNGram.checkLocal c3917M c3917S 1) c3917t.values = true := by
  decide +kernel
noncomputable def c3917 : VerifiedNonhalting4 := ⟨c3917M,
  GhostNGram.check_neverHalts c3917M c3917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3917t_closed)⟩
noncomputable def c3918M : Machine 4 := unpackMachine4 8940965377
noncomputable def c3918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc00230f830c00c033003c4f3e
noncomputable def c3918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3918t⟩
theorem c3918t_closed : every (GhostNGram.checkLocal c3918M c3918S 1) c3918t.values = true := by
  decide +kernel
noncomputable def c3918 : VerifiedNonhalting4 := ⟨c3918M,
  GhostNGram.check_neverHalts c3918M c3918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3918t_closed)⟩
noncomputable def c3919M : Machine 4 := unpackMachine4 8941285377
noncomputable def c3919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe30f83c200f833e0c080f1000800c00c03300c300c2
noncomputable def c3919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cc0f3c3cccf3fcccf3f3ccf3330cfc33fccfff3
noncomputable def c3919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3919tl c3919tr
noncomputable def c3919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3919t⟩
theorem c3919tl_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tl.values = true := by
  decide +kernel
theorem c3919tr_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919tr.values = true := by
  decide +kernel
theorem c3919t_closed : every (GhostNGram.checkLocal c3919M c3919S 1) c3919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3919tl c3919tr (by decide +kernel) c3919tl_closed c3919tr_closed
noncomputable def c3919 : VerifiedNonhalting4 := ⟨c3919M,
  GhostNGram.check_neverHalts c3919M c3919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3919t_closed)⟩
noncomputable def c3920M : Machine 4 := unpackMachine4 8941445377
noncomputable def c3920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333fcf3fccc0f30fcfc333cf803300080300c300f130f8333
noncomputable def c3920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3920t⟩
theorem c3920t_closed : every (GhostNGram.checkLocal c3920M c3920S 1) c3920t.values = true := by
  decide +kernel
noncomputable def c3920 : VerifiedNonhalting4 := ⟨c3920M,
  GhostNGram.check_neverHalts c3920M c3920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3920t_closed)⟩
noncomputable def c3921M : Machine 4 := unpackMachine4 8941765377
noncomputable def c3921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c000bc33
noncomputable def c3921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3921t⟩
theorem c3921t_closed : every (GhostNGram.checkLocal c3921M c3921S 1) c3921t.values = true := by
  decide +kernel
noncomputable def c3921 : VerifiedNonhalting4 := ⟨c3921M,
  GhostNGram.check_neverHalts c3921M c3921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3921t_closed)⟩
noncomputable def c3922M : Machine 4 := unpackMachine4 8942085377
noncomputable def c3922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c000bc33
noncomputable def c3922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3922t⟩
theorem c3922t_closed : every (GhostNGram.checkLocal c3922M c3922S 1) c3922t.values = true := by
  decide +kernel
noncomputable def c3922 : VerifiedNonhalting4 := ⟨c3922M,
  GhostNGram.check_neverHalts c3922M c3922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3922t_closed)⟩
noncomputable def c3923M : Machine 4 := unpackMachine4 8942245377
noncomputable def c3923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f300ccc3e3cf80f100c030c000bc33
noncomputable def c3923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3923t⟩
theorem c3923t_closed : every (GhostNGram.checkLocal c3923M c3923S 1) c3923t.values = true := by
  decide +kernel
noncomputable def c3923 : VerifiedNonhalting4 := ⟨c3923M,
  GhostNGram.check_neverHalts c3923M c3923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3923t_closed)⟩
noncomputable def c3924M : Machine 4 := unpackMachine4 8942885377
noncomputable def c3924tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc33c0c00c0330303030c
noncomputable def c3924tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbff200fbf3230cbc323ccbcf2
noncomputable def c3924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3924tll c3924tlr
noncomputable def c3924trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccfffe3cfbf3ef3f8c33
noncomputable def c3924trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c3924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3924trl c3924trr
noncomputable def c3924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3924tl c3924tr
noncomputable def c3924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3924t⟩
theorem c3924tll_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tll.values = true := by
  decide +kernel
theorem c3924tlr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tlr.values = true := by
  decide +kernel
theorem c3924tl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3924tll c3924tlr (by decide +kernel) c3924tll_closed c3924tlr_closed
theorem c3924trl_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924trl.values = true := by
  decide +kernel
theorem c3924trr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924trr.values = true := by
  decide +kernel
theorem c3924tr_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3924trl c3924trr (by decide +kernel) c3924trl_closed c3924trr_closed
theorem c3924t_closed : every (GhostNGram.checkLocal c3924M c3924S 1) c3924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3924tl c3924tr (by decide +kernel) c3924tl_closed c3924tr_closed
noncomputable def c3924 : VerifiedNonhalting4 := ⟨c3924M,
  GhostNGram.check_neverHalts c3924M c3924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3924t_closed)⟩
noncomputable def c3925M : Machine 4 := unpackMachine4 8943045377
noncomputable def c3925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcf33ccff33ffccc3330f8f3e03c40300cc030c00cbc33
noncomputable def c3925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3925t⟩
theorem c3925t_closed : every (GhostNGram.checkLocal c3925M c3925S 1) c3925t.values = true := by
  decide +kernel
noncomputable def c3925 : VerifiedNonhalting4 := ⟨c3925M,
  GhostNGram.check_neverHalts c3925M c3925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3925t_closed)⟩
noncomputable def c3926M : Machine 4 := unpackMachine4 8943365377
noncomputable def c3926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f803e0fc403230f830c3c300f000c033030300f1
noncomputable def c3926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffc3c0cff33fcf3ffccf3330cfc33fccfc0f
noncomputable def c3926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3926tl c3926tr
noncomputable def c3926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3926t⟩
theorem c3926tl_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tl.values = true := by
  decide +kernel
theorem c3926tr_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926tr.values = true := by
  decide +kernel
theorem c3926t_closed : every (GhostNGram.checkLocal c3926M c3926S 1) c3926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3926tl c3926tr (by decide +kernel) c3926tl_closed c3926tr_closed
noncomputable def c3926 : VerifiedNonhalting4 := ⟨c3926M,
  GhostNGram.check_neverHalts c3926M c3926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3926t_closed)⟩
noncomputable def c3927M : Machine 4 := unpackMachine4 8943525377
noncomputable def c3927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c030c00cbc33
noncomputable def c3927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3927t⟩
theorem c3927t_closed : every (GhostNGram.checkLocal c3927M c3927S 1) c3927t.values = true := by
  decide +kernel
noncomputable def c3927 : VerifiedNonhalting4 := ⟨c3927M,
  GhostNGram.check_neverHalts c3927M c3927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3927t_closed)⟩
noncomputable def c3928M : Machine 4 := unpackMachine4 8943685377
noncomputable def c3928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80f20fc80f100c030c00c8f3e
noncomputable def c3928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3928t⟩
theorem c3928t_closed : every (GhostNGram.checkLocal c3928M c3928S 1) c3928t.values = true := by
  decide +kernel
noncomputable def c3928 : VerifiedNonhalting4 := ⟨c3928M,
  GhostNGram.check_neverHalts c3928M c3928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3928t_closed)⟩
noncomputable def c3929M : Machine 4 := unpackMachine4 8943845377
noncomputable def c3929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccc3e3cf80f100c030c00cbf33
noncomputable def c3929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3929t⟩
theorem c3929t_closed : every (GhostNGram.checkLocal c3929M c3929S 1) c3929t.values = true := by
  decide +kernel
noncomputable def c3929 : VerifiedNonhalting4 := ⟨c3929M,
  GhostNGram.check_neverHalts c3929M c3929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3929t_closed)⟩
noncomputable def c3930M : Machine 4 := unpackMachine4 8940805397
noncomputable def c3930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccf3e00cc0f100c030c30fbf33
noncomputable def c3930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3930t⟩
theorem c3930t_closed : every (GhostNGram.checkLocal c3930M c3930S 1) c3930t.values = true := by
  decide +kernel
noncomputable def c3930 : VerifiedNonhalting4 := ⟨c3930M,
  GhostNGram.check_neverHalts c3930M c3930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3930t_closed)⟩
noncomputable def c3931M : Machine 4 := unpackMachine4 8940805457
noncomputable def c3931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc0f133c4f3c00c033cfcf3cf1
noncomputable def c3931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3931t⟩
theorem c3931t_closed : every (GhostNGram.checkLocal c3931M c3931S 1) c3931t.values = true := by
  decide +kernel
noncomputable def c3931 : VerifiedNonhalting4 := ⟨c3931M,
  GhostNGram.check_neverHalts c3931M c3931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3931t_closed)⟩
noncomputable def c3932M : Machine 4 := unpackMachine4 8940965477
noncomputable def c3932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c3932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc33333fcc2f3c4c023308c3e
noncomputable def c3932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3932tl c3932tr
noncomputable def c3932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3932t⟩
theorem c3932tl_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tl.values = true := by
  decide +kernel
theorem c3932tr_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932tr.values = true := by
  decide +kernel
theorem c3932t_closed : every (GhostNGram.checkLocal c3932M c3932S 1) c3932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3932tl c3932tr (by decide +kernel) c3932tl_closed c3932tr_closed
noncomputable def c3932 : VerifiedNonhalting4 := ⟨c3932M,
  GhostNGram.check_neverHalts c3932M c3932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3932t_closed)⟩
noncomputable def c3933M : Machine 4 := unpackMachine4 8941765477
noncomputable def c3933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30fbc3303c40300cf0cc2
noncomputable def c3933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3933t⟩
theorem c3933t_closed : every (GhostNGram.checkLocal c3933M c3933S 1) c3933t.values = true := by
  decide +kernel
noncomputable def c3933 : VerifiedNonhalting4 := ⟨c3933M,
  GhostNGram.check_neverHalts c3933M c3933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3933t_closed)⟩
noncomputable def c3934M : Machine 4 := unpackMachine4 8942085477
noncomputable def c3934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3f08c3e0cf80f100c03300cf0cc2
noncomputable def c3934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c3934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3934tl c3934tr
noncomputable def c3934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3934t⟩
theorem c3934tl_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tl.values = true := by
  decide +kernel
theorem c3934tr_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934tr.values = true := by
  decide +kernel
theorem c3934t_closed : every (GhostNGram.checkLocal c3934M c3934S 1) c3934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3934tl c3934tr (by decide +kernel) c3934tl_closed c3934tr_closed
noncomputable def c3934 : VerifiedNonhalting4 := ⟨c3934M,
  GhostNGram.check_neverHalts c3934M c3934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3934t_closed)⟩
noncomputable def c3935M : Machine 4 := unpackMachine4 8942245477
noncomputable def c3935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcff33f3cc30f3cf8fc230f80f100c033c330bc33
noncomputable def c3935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3935t⟩
theorem c3935t_closed : every (GhostNGram.checkLocal c3935M c3935S 1) c3935t.values = true := by
  decide +kernel
noncomputable def c3935 : VerifiedNonhalting4 := ⟨c3935M,
  GhostNGram.check_neverHalts c3935M c3935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3935t_closed)⟩
noncomputable def c3936M : Machine 4 := unpackMachine4 8942885477
noncomputable def c3936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc0f133c8f3c00c033cfcf3cf2
noncomputable def c3936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3936t⟩
theorem c3936t_closed : every (GhostNGram.checkLocal c3936M c3936S 1) c3936t.values = true := by
  decide +kernel
noncomputable def c3936 : VerifiedNonhalting4 := ⟨c3936M,
  GhostNGram.check_neverHalts c3936M c3936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3936t_closed)⟩
noncomputable def c3937M : Machine 4 := unpackMachine4 8943045477
noncomputable def c3937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30f8cf2f3cbc3303c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c3937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3937t⟩
theorem c3937t_closed : every (GhostNGram.checkLocal c3937M c3937S 1) c3937t.values = true := by
  decide +kernel
noncomputable def c3937 : VerifiedNonhalting4 := ⟨c3937M,
  GhostNGram.check_neverHalts c3937M c3937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3937t_closed)⟩
noncomputable def c3938M : Machine 4 := unpackMachine4 8943365477
noncomputable def c3938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c00c0c3cf0f3f3c
noncomputable def c3938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3ef0c8cf2f3c8cfe
noncomputable def c3938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3938tl c3938tr
noncomputable def c3938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3938t⟩
theorem c3938tl_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tl.values = true := by
  decide +kernel
theorem c3938tr_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938tr.values = true := by
  decide +kernel
theorem c3938t_closed : every (GhostNGram.checkLocal c3938M c3938S 1) c3938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3938tl c3938tr (by decide +kernel) c3938tl_closed c3938tr_closed
noncomputable def c3938 : VerifiedNonhalting4 := ⟨c3938M,
  GhostNGram.check_neverHalts c3938M c3938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3938t_closed)⟩
noncomputable def c3939M : Machine 4 := unpackMachine4 8943685477
noncomputable def c3939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cccf200c033c03c4c3e
noncomputable def c3939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3939t⟩
theorem c3939t_closed : every (GhostNGram.checkLocal c3939M c3939S 1) c3939t.values = true := by
  decide +kernel
noncomputable def c3939 : VerifiedNonhalting4 := ⟨c3939M,
  GhostNGram.check_neverHalts c3939M c3939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3939t_closed)⟩
noncomputable def c3940M : Machine 4 := unpackMachine4 8943845477
noncomputable def c3940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cff3cfc33fccfff330f8cf23fc833c00c033003c4f3e
noncomputable def c3940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3940t⟩
theorem c3940t_closed : every (GhostNGram.checkLocal c3940M c3940S 1) c3940t.values = true := by
  decide +kernel
noncomputable def c3940 : VerifiedNonhalting4 := ⟨c3940M,
  GhostNGram.check_neverHalts c3940M c3940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3940t_closed)⟩
noncomputable def c3941M : Machine 4 := unpackMachine4 8940805497
noncomputable def c3941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcccf3f3cfff3f0ccc3e3cf833c00c033003c7f33
noncomputable def c3941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3941t⟩
theorem c3941t_closed : every (GhostNGram.checkLocal c3941M c3941S 1) c3941t.values = true := by
  decide +kernel
noncomputable def c3941 : VerifiedNonhalting4 := ⟨c3941M,
  GhostNGram.check_neverHalts c3941M c3941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3941t_closed)⟩
noncomputable def c3942M : Machine 4 := unpackMachine4 8940805537
noncomputable def c3942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf80fc03c43f130f033c00c00f00fc0f3c
noncomputable def c3942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3942tl c3942tr
noncomputable def c3942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3942t⟩
theorem c3942tl_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tl.values = true := by
  decide +kernel
theorem c3942tr_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942tr.values = true := by
  decide +kernel
theorem c3942t_closed : every (GhostNGram.checkLocal c3942M c3942S 1) c3942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3942tl c3942tr (by decide +kernel) c3942tl_closed c3942tr_closed
noncomputable def c3942 : VerifiedNonhalting4 := ⟨c3942M,
  GhostNGram.check_neverHalts c3942M c3942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3942t_closed)⟩
noncomputable def c3943M : Machine 4 := unpackMachine4 8940805557
noncomputable def c3943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c033c03c7c33
noncomputable def c3943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3943t⟩
theorem c3943t_closed : every (GhostNGram.checkLocal c3943M c3943S 1) c3943t.values = true := by
  decide +kernel
noncomputable def c3943 : VerifiedNonhalting4 := ⟨c3943M,
  GhostNGram.check_neverHalts c3943M c3943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3943t_closed)⟩
noncomputable def c3944M : Machine 4 := unpackMachine4 8940965577
noncomputable def c3944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f833c00c003c03c4f3e
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3944t⟩
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  decide +kernel
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 8941285577
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3e0cf8f3e03c40c200c03300cf003e
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cff3ccff33ccff3333cfff3
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 8941445577
noncomputable def c3946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf003fcf3ffcc30ff0ccc3e3cf80f100c033c030bf33
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3946t⟩
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  decide +kernel
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 8941765577
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc0c230f833c00c033003c4f3e
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 8942085577
noncomputable def c3948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f830203080f100c033c0008f3e
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3948t⟩
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  decide +kernel
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 8942245577
noncomputable def c3949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccff3cff3303cc3f3f0ccc3e3cf80f100c033c0308333
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3949t⟩
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  decide +kernel
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 8942565577
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c40f230f833c00c003c30f0f3c
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 8942885577
noncomputable def c3951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf80f100c033c03cbc33
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3951t⟩
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  decide +kernel
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 8943045577
noncomputable def c3952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccfffcff33f3ccc0f3cf80f230f833c00c003c03c7c33
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3952t⟩
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  decide +kernel
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 8943365577
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e0fc40f23cf833c3cf003c00c03f030f00f1
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 8943525577
noncomputable def c3954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe03c8c3e3cf8f3c03c4c3c00c003c0cf03f1
noncomputable def c3954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cc0ff03fcf3f0cff33ffccf0f
noncomputable def c3954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3954tl c3954tr
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3954t⟩
theorem c3954tl_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tl.values = true := by
  decide +kernel
theorem c3954tr_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954tr.values = true := by
  decide +kernel
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3954tl c3954tr (by decide +kernel) c3954tl_closed c3954tr_closed
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 8943685577
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc3f230f80f100c033c03c8f3e
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 8943845577
noncomputable def c3956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f3fccfcf3ffccc3e3cf80f100c033c03cbc33
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3956t⟩
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  decide +kernel
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 8940805597
noncomputable def c3957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f303cfcf3ffccf3ef0cc0f100c033c30fbf33
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3957t⟩
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  decide +kernel
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 10220813217
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13037cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e0c34f0dfc34cfe
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 10220821217
noncomputable def c3959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0ccccf0c3403003c4c3e
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3959t⟩
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  decide +kernel
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 10221789217
noncomputable def c3960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff330f80c20f080f100c03300c34f3e
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3960t⟩
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  decide +kernel
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 10223389217
noncomputable def c3961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf200cb0323c34c0d0c343cd0fc4ff003c4cf000c00f00fc000d
noncomputable def c3961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccf3ff8cfe0ff8c3e0fcb3f203fbc33
noncomputable def c3961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c3961tl c3961tr
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3961t⟩
theorem c3961tl_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tl.values = true := by
  decide +kernel
theorem c3961tr_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961tr.values = true := by
  decide +kernel
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c3961tl c3961tr (by decide +kernel) c3961tl_closed c3961tr_closed
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 10220837217
noncomputable def c3962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f30fccc3e00c00f10c37c33
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3962t⟩
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  decide +kernel
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 10220853217
noncomputable def c3963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff330f8f3e00c00f10c37c33
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3963t⟩
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  decide +kernel
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 10221021217
noncomputable def c3964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403103c70f000c3030ccc33f0
noncomputable def c3964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d3fc7ff10037c0d
noncomputable def c3964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3964tll c3964tlr
noncomputable def c3964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefff8f3e3c08c3ef0fbf3e
noncomputable def c3964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c3964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c3964trl c3964trr
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3964t⟩
theorem c3964tll_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tll.values = true := by
  decide +kernel
theorem c3964tlr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tlr.values = true := by
  decide +kernel
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3964tll c3964tlr (by decide +kernel) c3964tll_closed c3964tlr_closed
theorem c3964trl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964trl.values = true := by
  decide +kernel
theorem c3964trr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964trr.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c3964trl c3964trr (by decide +kernel) c3964trl_closed c3964trr_closed
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 10222621217
noncomputable def c3965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c3965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333cc8c3e3cfbf33
noncomputable def c3965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3965tl c3965tr
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3965t⟩
theorem c3965tl_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tl.values = true := by
  decide +kernel
theorem c3965tr_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965tr.values = true := by
  decide +kernel
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3965tl c3965tr (by decide +kernel) c3965tl_closed c3965tr_closed
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 10221029217
noncomputable def c3966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc00230f80f100c03300c34f3e
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  decide +kernel
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 10221829217
noncomputable def c3967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffccfcf3ffccc3e3cf830d00c00f1000bc33
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3967t⟩
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  decide +kernel
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 10222629217
noncomputable def c3968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c430d0334cf000c0c303cc0ff0
noncomputable def c3968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc330cc8c3e3cfbf33
noncomputable def c3968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3968tl c3968tr
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3968t⟩
theorem c3968tl_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tl.values = true := by
  decide +kernel
theorem c3968tr_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968tr.values = true := by
  decide +kernel
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3968tl c3968tr (by decide +kernel) c3968tl_closed c3968tr_closed
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 10220877217
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc0f3f3cfff3f0ccf3e00cc30d00c00f130fbf33
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 10220893237
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33333f3fdccf43fd30f80f1c3c700c00c0cf0333033d
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 10220893337
noncomputable def c3971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4fcc03c430c00c0cf03fc0ccc
noncomputable def c3971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff3330f8f3ef0cfcf3
noncomputable def c3971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3971tl c3971tr
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971tl_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tl.values = true := by
  decide +kernel
theorem c3971tr_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971tr.values = true := by
  decide +kernel
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3971tl c3971tr (by decide +kernel) c3971tl_closed c3971tr_closed
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 10220893357
noncomputable def c3972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4c3ef0cc0f100c0cf0333033d
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3972t⟩
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  decide +kernel
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 10220893437
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cfc03c433df3c3c3c00c3c3033c0cfc
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30fbc33333cffd33f7cfd0ff7ffd
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 10220893477
noncomputable def c3974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4cfc00c0cf0f3c3cfc
noncomputable def c3974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3e0ff4ffdfff7c3e
noncomputable def c3974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3974tl c3974tr
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3974t⟩
theorem c3974tl_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tl.values = true := by
  decide +kernel
theorem c3974tr_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974tr.values = true := by
  decide +kernel
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3974tl c3974tr (by decide +kernel) c3974tl_closed c3974tr_closed
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 10220893497
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc03c4c3df3c3c3c00c3c3033c0cfc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc3ef0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 1) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 10220893537
noncomputable def c3976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c3976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cffef0ccccf30f83fd3ff4f3d30f433d33f4cfe
noncomputable def c3976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3976tl c3976tr
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3976t⟩
theorem c3976tl_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tl.values = true := by
  decide +kernel
theorem c3976tr_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976tr.values = true := by
  decide +kernel
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3976tl c3976tr (by decide +kernel) c3976tl_closed c3976tr_closed
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 10220893557
noncomputable def c3977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff4c3ef0cc0f100c0cf033f033d
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3977t⟩
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  decide +kernel
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 10220893577
noncomputable def c3978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc3e0ffbc3303c433d00c0cf033f03fd
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  decide +kernel
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 10220901217
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30fbc3ef0cc33d3cf4cf100c00f1f3c7f3d
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 10220933237
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d30f8c3d03c43f10cf400c0c300f000c03300fc00cc
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 10220933257
noncomputable def c3981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03c43f100c00f0033003d
noncomputable def c3981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tl.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981tr.values = true := by
  decide +kernel
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 10220933337
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8c3d0cf4f3d03300f100c033003c03f1
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33ffbc33fccfc0f
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 10220933397
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe3cf4c3e3cf83f130f40cc00c00f003c433d
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c3f3ffcc0f30ccff33f3cfc0f
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 10220933437
noncomputable def c3984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c3984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c43f130f4ffc33f3cfc0ff3ffc
noncomputable def c3984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3984tll c3984tlr
noncomputable def c3984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8c3e3cf8cfef3f4ffd3cf7f3d33f7ffd
noncomputable def c3984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0ffccfcf3ffcff0f
noncomputable def c3984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3984trl c3984trr
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3984t⟩
theorem c3984tll_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tll.values = true := by
  decide +kernel
theorem c3984tlr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tlr.values = true := by
  decide +kernel
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3984tll c3984tlr (by decide +kernel) c3984tll_closed c3984tlr_closed
theorem c3984trl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984trl.values = true := by
  decide +kernel
theorem c3984trr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984trr.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3984trl c3984trr (by decide +kernel) c3984trl_closed c3984trr_closed
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 10220933457
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f833d3cf4c3e03c43f100c00f003f0c3d
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
